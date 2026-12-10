# Corrections and differences from the paper

This document concerns [arXiv:2310.18055v2](https://arxiv.org/abs/2310.18055v2),
8 November 2023. Page numbers refer to the printed paper. It records the
formula corrections, conventions and proof-route differences used by the
formalisation. [CORRESPONDENCE.md](CORRESPONDENCE.md) gives the full scope,
including supporting statements that are partial, conditional or missing.

## Corrections used by the formalisation

| ID | Kind | Printed location | Mathematical correction and justification | Effect on the main results |
| --- | --- | --- | --- | --- |
| C01 | Printed error | Definition 2.4, p. 8 | The ringing particle at level n advances, followed by the specified push on level n+1. The move sentence's index says n+1. The `birthUpdate` follows the trigger and Figure 1. | Fixes the birth-update convention used by the packed laws and height duality. |
| C02 | Printed error | Theorem 2.9, (10), p. 14 | Change the first term from negative to positive. The printed sign yields joint occupation −1 for two occupied sites at time zero on the homogeneous packed array. `packedKernel` uses the positive sign and the first spatial rate. | Corrects the kernel statement of Theorem 2.9; the actual packed law is unchanged. |
| C03 | Normalization convention | Theorem 2.24, (15), p. 18 | Use the same Vandermonde normalization in numerator and denominator before taking a repeated-parameter value. The raw ratio of alternants is 0/0 on the diagonal and literal Lean division would erase a nonzero time-zero transition. `levelAlternant` is a polynomial and `levelAlternant_agrees` compares on distinct nodes. | Gives the repeated-parameter meaning of Theorem 2.24 and the normalization used in 2.28. |
| C04 | Collision convention | Theorem 2.28 and Remark 2.29, pp. 19–20 | Bernoulli collision is exit from the strict chamber, so an adjacent simultaneous move can survive. The strict interlacing prescription on a geometric strip still kills when the horizontal intervals share an endpoint. | Specifies the survival event in Theorem 2.28; Bernoulli and geometric killing remain distinct. |
| C05 | Printed error | Proposition 7.11, pp. 70–72 | Separate the basis and particle indices in both endpoint determinants, which each have independent row and column indices. The last transition uses times M−1,M, and the terminal harmonic factor is at M. | Repairs the determinant factorization supporting the row-history laws of Theorem 2.14. |
| C06 | Printed error | Lemma 9.3, (109), p. 76 | With A = ψₗ and B = ψₗ⁻¹, BA is identity and AB at (x,y) is δₓᵧ−δ₀ᵧ. The witness x=y=0 rules out the printed two-sided identity. Theorems 9.5 and 9.6 use the inverse-first order, leaving their formulas intact. [Checked composition](InhomogeneousModels/EdgeCoordinates.lean) | Repairs the inverse calculation used by 9.5–9.6; their displayed edge formulas are retained. |
| C07 | Printed error | Theorem 2.37, (22), p. 23 | Multiply the determinant by the target weighted dimension divided by the packed dimension. This gives the stochastic law in (23). | Corrects the probability normalization in Theorem 2.37. |
| C08 | Alternative proof | §10 proof of Theorem 2.37, (121), (123)–(125) | Specialize the last generating variable to one after (121). Recover dominated row laws by contour coefficient recovery. These are separate proof-route decisions from (22), and no parameter-injectivity claim follows. | Changes the proof of extremality in Theorem 2.37; its conclusion is retained without parameter injectivity. |
| C09 | Printed error | Definition 12.4, pp. 94–95 | Exchange the east–west offsets in the urban-renewal weighting, with north and south as stated. The source figures and the size-two calculation give the repaired weighting. This changes the renewal proof used in 2.48 and 12.16, while the physical graph and source weights remain the ones specified in Definition 2.47. | Repairs the shuffle proof of Theorem 2.48 and 12.16; the physical cover weights are retained. |
| C10 | Printed error | Theorem 2.50, first integral, p. 31 | Use the chronological product l = r′, …, r−1 when r > r′. The printed bounds reverse these endpoints. | Corrects the propagation term in Theorem 2.50. |
| C11 | Printed error | (132), p. 105; Theorem 13.7, p. 106; Theorem 2.50, second integral, p. 31 | Use 1/aₘ, the rate at the first spatial coordinate of the displayed kernel K[(r,m);(r′,k)], in place of 1/aₖ. The change agrees with (141). | Corrects the scalar limit and finite matrix kernels; no general matrix asymptotic result is added. |

## Additional printed discrepancies

1. **C12. Theorem 2.20, p. 17.** Insert “pairwise distinct” before
   $x_1,\ldots,x_n\in\mathbb Z$, or index the formula directly by a
   finite set of sites. The printed statement with repeats is false.
   For every σ>0 the limit has at least one point almost surely.
   Countability gives a site x with positive singleton inclusion
   probability. Asking for x twice has that same probability, while the
   determinant has identical rows and is zero. The finite-set theorem and its
   injective indexed adapter use the distinct-site formulation.
   [Exact theorem](InhomogeneousModels/BesselTheorem.lean)

   **Effect.** Theorem 2.20 uses finite sets or pairwise distinct indexed
   sites. The weak occupation limit and ordered-point convergence are retained.

2. **C13. Equation (133), p. 105.** Replace the left side $R_N(z,w)$ by
   $R_N(w,z)$ while keeping the right side
   $(z-w)^{-1}[0\ I]Y(w)^{-1}Y(z)[I\ 0]^{\mathsf T}$.
   This is the order in (138)–(140) and in the Lean
   `reproducingKernel_eq_rhp`. It is a separate source reading from
   the rate correction in (132). A block reproducer need not
   be symmetric in its two variables.
   [Lean identity](InhomogeneousModels/BlockToeplitzRHPReproduction.lean)

   For example take $a_x=1$, block size and path block count both 2,
   endpoint shift $M=1$, two steps, and $f_0=I$.
   With $s=z-1$, let $f_1(z)=-(B+sA+s^2I)$, where
   $A=\operatorname{diag}(1,0)$, $C=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$
   and $B=A^2+C$. In the monomial basis the Gram matrix is
   $H=\left(\begin{smallmatrix}I&A\\A&B\end{smallmatrix}\right)$.
   The actual Gram determinant is $\det H=\det C=3$, as the two
   block basis changes have determinant one. The identity first step
   forces the single packed intermediate row, so this is a genuine
   positive bridge. In the reproducer
   $[I,(w-1)I]H^{-1}[I;(z-1)I]$, the linear coefficients in the
   two variables differ by the commutator of $A$ and $C^{-1}$.
   At $w=1,z=2$ the difference from the swapped kernel is
   $-AC^{-1}+C^{-1}A\ne0$. Thus a change of both variable names
   cannot justify the printed identity with its current left side.

   The arbitrary piecewise-smooth contour RHP is a separate scope gap.
   The circular RHP theorem is used here; the finite probability
   and polynomial contour calculation already have a general contour
   interface.

   **Effect.** The finite matrix theorem uses the reproducer in this order.
   The circular RHP result is retained; this correction does not supply the
   broader general-contour or matrix asymptotic statements.

## Supporting calculations

The following local discrepancies are resolved in the stated mathematical conventions.

- **C14. Lemma 3.5, p. 39.** The proof says $y\le x$ in the zero-support sentence.
  The correct condition is $y<x$. The contour residue at the
  diagonal is included in the row sum. [Scalar sum](InhomogeneousModels/ScalarComposition.lean)

  **Effect.** Repairs a scalar summation proof used by the row laws; no
  principal theorem statement is changed.
- **C15. Proposition 5.13, pp. 57–59.** The proof reverses the inequality between the
  start and the cap in prose. The blocking calculation and Lean's
  supported geometric intervals have start at most cap.
  [Geometric coupling](InhomogeneousModels/GeometricCoupling.lean)

  **Effect.** Retains the geometric update and its conditioned law using
  the supported interval; no principal conclusion is weakened.
- **C16. Section 8, p. 72, and (17), p. 20.** Section 8 uses a product of $c_{t,\gamma_i}$ in two killed
  determinant displays. The scalar gauge needs inverses, as in
  Proposition 6.3 and (15). For a unit-rate one-particle pure-birth
  walk tilted by γ=1, at t=1 the actual zero-displacement probability
  is $e^{-2}$. The printed positive factor gives 1. The Lean
  gauge uses the inverse, so the discrepancy does not add a premise
  to 2.28. At the homogeneous Bernoulli field $a_x=1$, the
  right side of (17) is undefined in print for a comparison between
  two parameters. Lean's totalized division makes that strict case
  empty, while the one-particle condition is vacuous.
  [Discrete gauge](InhomogeneousModels/ConditionedDiscretePath.lean) · [Continuous gauge](InhomogeneousModels/ConditionedBirthGauge.lean)

  **Effect.** Theorem 2.28 uses the inverse gauge and its explicit drift
  hypotheses. The undefined printed homogeneous comparison is not evaluated
  as a real fraction or used to assert a new equal-drift theorem.
- **C17. Section 14, p. 116, (146)–(147).** In §14, the auxiliary $a_i^{(N)}$ uses a subtraction of N
  where the factors in (147) require a subtraction of ζ. Lean follows
  (147). The negative centered offsets in (146) require reciprocal
  finite products. The convergence proof also establishes the upper
  tail bound needed to recover ordered top points from the weak
  occupation limit. [Rate product](InhomogeneousModels/BesselRateLimit.lean) · [Offsets](InhomogeneousModels/BesselKernelLimitOffsets.lean)

  **Effect.** Repairs the scaling and negative-offset calculation supporting
  Theorem 2.20 and supplies the tail control for its ordered-point limit.

## Scope of these differences

The ten Section 2 theorem exports and Theorems 9.5–9.6 use the mathematical
readings above. Propositions 2.40 and 2.43 provide the height involution and
simultaneous all-times stability. The finite matrix bridge correlation law
and circular RHP use the corrected rate and reproducer order. These results
do not assert the general-contour RHP or the general matrix asymptotics of
Section 13. The Bessel contour comparison covers concentric circles; general
nested contour deformation remains outside the proved scope.

## Implementation index

| Correction | Lean implementation |
| --- | --- |
| C01 | `birthUpdate` in [Dynamics.lean](InhomogeneousModels/Dynamics.lean). |
| C02 | `packedKernel` in [Correlations.lean](InhomogeneousModels/Correlations.lean). |
| C03 | `levelAlternant_agrees` in [LevelTilt.lean](InhomogeneousModels/LevelTilt.lean). |
| C04 | Discrete survivor events in [ConditionedDiscretePath.lean](InhomogeneousModels/ConditionedDiscretePath.lean) and the conditioned conclusions in [Theorem228Discrete.lean](InhomogeneousModels/Theorem228Discrete.lean). |
| C05 | `proposition711_discrete_history` in [DiscreteRowHistory.lean](InhomogeneousModels/DiscreteRowHistory.lean) and `proposition711_continuous` in [RowHistory.lean](InhomogeneousModels/RowHistory.lean). |
| C06 | `psiLeft_compose_psiLeftInv` in [EdgeCoordinates.lean](InhomogeneousModels/EdgeCoordinates.lean). |
| C07 | `correctedMassComplex_eq_rowHKernel` in [GraphDualitySourceMass.lean](InhomogeneousModels/GraphDualitySourceMass.lean). |
| C08 | Dominated coefficient recovery in [GraphDualityInversion.lean](InhomogeneousModels/GraphDualityInversion.lean) and its final use in [GraphDualityTheorem.lean](InhomogeneousModels/GraphDualityTheorem.lean). |
| C09 | `correctedRenewal` in [AztecGeometryRenewal.lean](InhomogeneousModels/AztecGeometryRenewal.lean). |
| C10–C11 | `bridgeSourceLimitKernel` in [Theorem250Statement.lean](InhomogeneousModels/Theorem250Statement.lean), and the finite matrix formula in [BlockToeplitzBridgeKernelIntegral.lean](InhomogeneousModels/BlockToeplitzBridgeKernelIntegral.lean). |

The limitations in CORRESPONDENCE.md describe the range of the supplied
formalisation and introduce no corrected mathematical assertion for the
parts of the paper outside that range.
