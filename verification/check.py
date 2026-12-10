"""Validate the source inventory, Lean contracts and packaged interfaces."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib

from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def load(name):
    return json.loads((ROOT / name).read_text())


def payload():
    return {p.relative_to(ROOT).as_posix(): p for p in ROOT.rglob('*')
            if p.is_file() and not any(x in {'.lake', '.git', '__pycache__'}
                                      for x in p.relative_to(ROOT).parts)}


def validate():
    if not __debug__:
        raise SystemExit('Run Python without optimization.')
    self_test()
    files = payload()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        assert name in files and not files[name].is_symlink(), name
        assert hashlib.sha256(files[name].read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    assert set(files) == set(expected) | {'verification/files.sha256'}, 'File inventory differs'
    assert not (ROOT / '.github').exists(), 'Unexpected automation directory'
    assert not any(p.is_symlink() for name, p in files.items()), 'Unexpected symlink'
    contracts = load('verification/lean-sources.json')
    assert set(contracts) | {'verification/Check.lean'} == {n for n in files if n.endswith('.lean')}
    holes = []
    for name in contracts:
        raw = files[name].read_text()
        assert token_hash(raw) == contracts[name]['executable_token_sha256'], name
        for kind, text in spans(raw):
            if kind == 'identifier' and text in {'sorry', 'admit', 'axiom'}:
                holes.append((name, text))
    assert len(holes) == 25 and all(word == 'sorry' and name in {
        'comparators/ComparatorChecks/Challenge.lean',
        'comparators/ComparatorChecks/Matrix/Challenge.lean'} for name, word in holes), holes
    sources = load('verification/source.json')
    assert sources['mathematical_source_sha256'] == hashlib.sha256(
        json.dumps(contracts, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert (ROOT / 'lean-toolchain').read_text().strip() == sources['lean'] == 'leanprover/lean4:v4.35.0'
    packages = {p['name']: p for p in load('lake-manifest.json')['packages']}
    public_pins = {n: p['rev'] for n, p in packages.items() if p['type'] == 'git'}
    for p in packages.values():
        if p['type'] == 'git':
            assert re.fullmatch('[0-9a-f]{40}', p['rev'])
            assert p['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
        else:
            assert p['type'] == 'path' and (ROOT / p['dir']).is_dir(), p
    for location in ['', 'vendor/KM/', 'vendor/DetStructures/']:
        cfg = tomllib.loads((ROOT / location / 'lakefile.toml').read_text())
        manifest = load(location + 'lake-manifest.json')
        assert {p['name']: p['rev'] for p in manifest['packages'] if p['type'] == 'git'} == public_pins
        for dep in cfg.get('require', []):
            if 'path' in dep:
                assert (ROOT / location / dep['path']).is_dir(), dep
                assert 'git' not in dep
            else:
                assert dep['rev'] == public_pins[dep['name']], dep
    # Validate every project/companion import by its unchanged logical path.
    modules = set()
    for name in files:
        if not name.endswith('.lean'):
            continue
        rel = name
        for prefix in ['vendor/KM/', 'vendor/DetStructures/', 'comparators/']:
            if rel.startswith(prefix):
                rel = rel[len(prefix):]
                break
        modules.add(rel[:-5].replace('/', '.'))
    for name in contracts:
        raw = ''.join(t if k != 'comment' else ' ' for k, t in spans(files[name].read_text()))
        for module in re.findall(r'(?m)^\s*(?:public\s+|meta\s+)?import\s+(?:all\s+)?([\w.]+)', raw):
            assert module in modules or module.split('.')[0] in {'Mathlib', 'Lean', 'Init', 'Std', 'Lake', 'Batteries', 'Aesop', 'Qq', 'Plausible'}, (name, module)
    ledger = load('verification/statements.json')['statements']
    configured = set()
    for suite in ['principal', 'matrix']:
        cfg = load(f'comparators/ComparatorChecks/{suite}.json')
        assert set(cfg['permitted_axioms']) == AXIOMS
        assert not cfg.get('definition_names')
        assert cfg['challenge_module'] in modules and cfg['solution_module'] in modules
        configured.update(cfg['theorem_names'])
    assert configured == {s['declaration'] for s in ledger} and len(configured) == 25
    for s in ledger:
        text = (ROOT / s['challenge']).read_text()
        start = re.search(r'(?m)^theorem ' + re.escape(s['declaration'].split('.')[-1]) + r'\b', text).start()
        end = text.index(':= by', start)
        assert token_hash(text[start:end].rstrip()) == s['signature_token_sha256']
    for name, file in files.items():
        if file.suffix == '.md':
            for link in re.findall(r'\]\(([^)]+)\)', file.read_text()):
                target = link.split('#')[0].split(':')[0] if not link.startswith(('http:', 'https:')) else ''
                if target:
                    assert (file.parent / target).exists(), (name, link)
    print(f'PASS {len(files)} payload files, {len(contracts)} preserved Lean sources, 25 statements.')
    print('PASS hashes, isolated challenge placeholders, bundled imports, pins and documentation links.')


def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S)
    needed = {s['declaration'] for s in load('verification/statements.json')['statements']}
    found = set()
    for name, body in reports:
        assert {x.strip() for x in body.split(',') if x.strip()} <= AXIOMS, (name, body)
        found.add(name)
    assert needed <= found, sorted(needed - found)
    print('PASS all 25 comparison declarations have permitted axiom reports.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    axiom_log(args.axiom_log) if args.axiom_log else validate()
