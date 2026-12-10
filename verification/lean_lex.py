import hashlib
import re
CHAR = re.compile("'(?:\\\\(?:u\\{[0-9A-Fa-f]+\\}|x[0-9A-Fa-f]{2}|.)|[^\\\\'\\n])'")
RAW = re.compile('r(#+)?"')

def block_end(s, start):
    depth, i = (1, start + 2)
    while depth:
        if i >= len(s):
            raise ValueError(f'Unterminated block comment at {start}')
        if s.startswith('/-', i):
            depth += 1
            i += 2
        elif s.startswith('-/', i):
            depth -= 1
            i += 2
        else:
            i += 1
    return i

def string_end(s, start, interpolated=False):
    i = start + 1
    while i < len(s):
        if s[i] == '\\':
            i += 2
        elif s[i] == '"':
            return i + 1
        elif interpolated and s.startswith('{{', i):
            i += 2
        elif interpolated and s[i] == '{':
            i = expression_end(s, i)
        else:
            i += 1
    raise ValueError(f'Unterminated string at {start}')

def expression_end(s, start):
    i, depth = (start + 1, 1)
    while i < len(s):
        if s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end
        elif s.startswith('/-', i):
            i = block_end(s, i)
        elif s[i] == '"':
            i = string_end(s, i, i > 0 and s[i - 1] == '!')
        elif (m := RAW.match(s, i)):
            close = '"' + (m.group(1) or '')
            end = s.find(close, m.end())
            if end < 0:
                raise ValueError('Unterminated raw string')
            i = end + len(close)
        elif (m := CHAR.match(s, i)):
            i = m.end()
        elif s[i] == '«':
            end = s.find('»', i + 1)
            if end < 0:
                raise ValueError('Unterminated quoted identifier')
            i = end + 1
        elif s[i] == '{':
            depth += 1
            i += 1
        elif s[i] == '}':
            depth -= 1
            i += 1
            if depth == 0:
                return i
        else:
            i += 1
    raise ValueError('Unterminated interpolation')

def spans(s):
    i = 0
    while i < len(s):
        start = i
        if s[i].isspace():
            while i < len(s) and s[i].isspace():
                i += 1
            kind = 'space'
        elif s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end
            kind = 'comment'
        elif s.startswith('/-', i):
            i = block_end(s, i)
            kind = 'comment'
        elif (m := RAW.match(s, i)):
            close = '"' + (m.group(1) or '')
            end = s.find(close, m.end())
            if end < 0:
                raise ValueError('Unterminated raw string')
            i, kind = (end + len(close), 'literal')
        elif s[i] == '"':
            i = string_end(s, i, i > 0 and s[i - 1] == '!')
            kind = 'literal'
        elif (m := CHAR.match(s, i)):
            i, kind = (m.end(), 'literal')
        elif s[i] == '«':
            end = s.find('»', i + 1)
            if end < 0:
                raise ValueError('Unterminated quoted identifier')
            i, kind = (end + 1, 'identifier')
        elif s[i].isalnum() or s[i] == '_':
            i += 1
            while i < len(s) and (s[i].isalnum() or s[i] in "_'₀₁₂₃₄₅₆₇₈₉"):
                i += 1
            kind = 'identifier'
        else:
            i += 1
            kind = 'symbol'
        yield (kind, s[start:i])

def tokens(s):
    return [(kind, text) for kind, text in spans(s) if kind not in ('space', 'comment')]

def token_hash(s):
    import json
    data = json.dumps(tokens(s), ensure_ascii=False, separators=(',', ':')).encode()
    return hashlib.sha256(data).hexdigest()

def self_test():
    assert token_hash('def x := 1 /- a /- b -/ c -/ + 2') == token_hash('def x := 1 + 2')
    assert token_hash('def x := "a b"') != token_hash('def x := "ab"')
    assert token_hash('def xy := 1') != token_hash('def x y := 1')
