# Erlangen Program at Large--1: Geometry of Invariants (`arXiv:math/0512416`)

## Source & Attribution

- **Title**: *Erlangen Program at Large--1: Geometry of Invariants*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2005 Vladimir V. Kisil (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/math/0512416 (`arXiv:math/0512416v6`, source file `parabolic1.tex`); DOI: https://doi.org/10.3842/SIGMA.2010.076; SIGMA 6 (2010), 076, 47 pages
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

This formalization covers all formalizable mathematical definitions, constructions, lemmas, propositions, corollaries, and examples of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416v6`; SIGMA 6 (2010), 076; compiled from `parabolic1.tex`) across Sections 2–8, completely proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- Section 1 consists of background commentary and an open-ended research question (Problem 1.1 on higher-dimensional generalizations) rather than a theorem.
- Thirty-two statement discrepancies in `parabolic1.tex` (sign typos, missing parentheses, omitted signature or determinant hypotheses, local-extremum vs. critical-point distinctions, and factor-of-2 conventions) are documented with compiling Lean counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).
- Every declaration lies strictly inside `namespace Papers.arxiv_math_0512416`, built on `PaperLib.Algebra.QuadraticAlgebra.SplitComplex` (`SplitComplex R`) and Mathlib's `CliffordAlgebra`, `DualNumber`, `Matrix.SpecialLinearGroup`, `Projectivization`, `intervalIntegral`, and `Hyperreal` (`ℝ*`).

## Module Guide

All modules are exported through [`Papers/arxiv_math_0512416.lean`](Papers/arxiv_math_0512416/):

1. [`CliffordAlgebra.lean`](Papers/arxiv_math_0512416/CliffordAlgebra.lean) — §2.1: Binary quadratic form `ephForm`, elliptic/parabolic/hyperbolic Clifford algebras `EPHClifford R σ := CliffordAlgebra (ephForm R σ)`, 4D coordinate equivalence `ephCliffordAlgEquiv`, even subalgebra equivalences (`ℂ`, `DualNumber R`, `SplitComplex R`, and null-coordinate `R × R`), Clifford conjugation, norm, right quotient `cliffDiv`, and `planeVec`.
2. [`SL2Moebius.lean`](Papers/arxiv_math_0512416/SL2Moebius.lean) — §2.1–§2.2: Clifford matrix realization `sl2ToClifford` (`sl2ToCliffordHom`), Möbius transformation `moebiusAct` on `K × K`, complex specialization, denominator cocycle, `SL(2, R)` action law, and the explicit Iwasawa `A N K` decomposition.
3. [`OrbitsAndCycles.lean`](Papers/arxiv_math_0512416/OrbitsAndCycles.lean) — §2.2–§2.3: `A`, `N`, `K` orbits, vertex curvature `kOrbit_curvature_at_vertex`, coaxal elliptic circles `kOrbit_elliptic_circle_coaxal`, derived vector fields, right-angle cone sections, `e₁` fix-subgroups (`subgroupK`, `subgroupN'`, `subgroupA'`, `subgroupA''_flip`) with general orbits, generation of `SL(2, ℝ)`, `CycleCoeffs`, `cycleQuadric`, and `transformCycleCoeffs`.
4. [`CycleSpaceFSCc.lean`](Papers/arxiv_math_0512416/CycleSpaceFSCc.lean) — §2.2–§2.3, §3.1–§3.2, §4.1: Simultaneous cone generators, `σ̊`-centre `cycleCenter`, projective cycle space `ProjCycle K`, Schwerdtfeger–Fillmore–Springer–Cnops matrices `fscMatrix` and Kirillov matrices, cycle determinant, inner product, focus, focal length, zero-radius cycles, self-adjoint cycles, and `IsCycleOrthogonal`.
5. [`OrthogonalityAndInversions.lean`](Papers/arxiv_math_0512416/OrthogonalityAndInversions.lean) — §4.1–§4.2: Orthogonality radical and `(C^⊥)^⊥`, zero-radius incidence, point-space extrapolation, uniqueness of orthogonality-preserving projective maps agreeing on zero-radius cycles (`projCycle_map_ext_of_zeroRadiusCycle`), `ghostCycle`, `cycleFracAct` and `cycleConjCoeffs`, cycle inversions, and reflections (including Yaglom's parabolic inversion of the second kind).
6. [`FocalOrthogonality.lean`](Papers/arxiv_math_0512416/FocalOrthogonality.lean) — §4.3: `IsFocalOrthogonal`, matrix-trace characterization, non-symmetry, `SL(2, R)`-invariance, `GL(2)` / `SL(2, ℝ)` factorization of self-adjoint cycle inversions (`gl2ToClifford`, `gl2MobiusAct`, `cycleRepGL2`, `cycleFracAct_and_conj_factorization_of_s1_n_eq_zero`), repaired polynomial/invariant criteria, and `fGhostCycle`.
7. [`MetricsConformality.lean`](Papers/arxiv_math_0512416/MetricsConformality.lean) — §5.1–§5.2: `cycleRadiusSq`, `cycleDiameterSq`, variational distance `ephDistSq` and `parabolicDistSq`, directed lengths `lengthFromCenterSq` and `lengthFromFocusSq`, Jacobian `moebiusDerivVec`, `IsSL2ConformalSq`, and complete EPH conformality characterizations (`isSL2ConformalSq_ephDistSq_iff`, `isSL2ConformalSq_lengthFromCenterSq_iff`, `isSL2ConformalSq_lengthFromFocusSq_iff`).
8. [`ArcLengthPerpendicularity.lean`](Papers/arxiv_math_0512416/ArcLengthPerpendicularity.lean) — §5.2 & §6.2: Focal conformality boundary witnesses, vertical parabolic conformality as `v' → +∞`, directional `t → 0` focal-length factors (`directionalFocalLengthFactor_parabolic`, `directionalFocalLengthFactor_nonparabolic`), and invariant curve arc-length `arcLengthEPH` (including along zero-radius parabolic arcs).
9. [`Perpendicularity.lean`](Papers/arxiv_math_0512416/Perpendicularity.lean) — §5.3: Local-extremum (`IsLocalExtrPerp`) and first-order (`IsPerpendicular`) perpendicularity, `flatLineCycle`, tangency and `(f-)`orthogonality connections, explicit perpendicular vectors across all four metric families (plus the second-derivative sufficiency test and mixed-signature inflection witness), and elliptic/parabolic/hyperbolic Euclidean angle-bisection specializations.
10. [`InfinitesimalCycles.lean`](Papers/arxiv_math_0512416/InfinitesimalCycles.lean) — §6.1–§6.2: Non-Archimedean formalization over Mathlib's `Hyperreal` (`ℝ*`, `Hyperreal.epsilon`), `IsInfinitesimalRadiusCycle`, `infCycle`, infinitesimal-scale invariance and `(f-)`orthogonality, sharp `σ = 0` infinitesimal conformality equivalence, and dual-number `ε`-truncation.
11. [`GlobalCayley.lean`](Papers/arxiv_math_0512416/GlobalCayley.lean) — §7.1–§8.2: Compactification at `zeroRadiusCycleInf`, stereographic projection on constant-curvature quadrics, two-sheeted hyperbolic double cover `HypDoubleCover`, elliptic and hyperbolic Cayley transforms (`SU(1, 1)` bridge and `hypCayleyConjAct` conformal invariance of `hypConformalDisk`/`hypConformalCircle`), and parabolic Cayley transforms `P_{σ_c}` on points and orbits.
12. [`ParabolicCayleyInfinitesimal.lean`](Papers/arxiv_math_0512416/ParabolicCayleyInfinitesimal.lean) — §8.3: Cycle Cayley extensions (`cayleyCycle`, `parabCayleyCycle`), `A`- and `K`-orbit parabolic Cayley geometry (`parabCayley_aOrbits_properties`, `parabCayley_kOrbits_focalLength`), invariance of infinitesimal-radius cycles and foci up to `O(ε²)`, focal-orthogonality equivalence for infinitesimal cycles under `P_{σ_c}`, and generic non-infinitesimal counterexamples.

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_math_0512416
```

## Formalization Notes

This section records statement discrepancies found while formalizing Vladimir V. Kisil, *Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416v6`; SIGMA 6 (2010), 076; `parabolic1.tex`) in Lean 4 under standard Lean axioms. For each entry, we cite the compiled location in `parabolic1.tex`, summarize the printed formula or condition vs. the repaired statement proved in `Papers/arxiv_math_0512416/`, and identify the compiling Lean counterexample satisfying the paper's standing assumptions.

---

### Section 2: Homogeneous Spaces, Orbits, and Cycles (`CycleSpaceFSCc.lean`, `OrbitsAndCycles.lean`, `MetricsConformality.lean`)

1. **Lemma 2.3(p) (`parabolic1.tex`, §2.2) — Parabolic directrix parenthesization**
   - **Printed statement**: The parabolic `K`-orbit passing through `(0, v/2)` has horizontal directrix through `(0, v - v⁻¹/2)`.
   - **Discrepancy and repair**: Missing parentheses alter `((v - v⁻¹)/2)` to `v - v⁻¹/2`. At `v = 2`, the vertex `(0, 1)` of `x² - y + 1 = 0` is at squared distance `1/16` from the focus `(0, 5/4)` and `1/16` from `y = (v - v⁻¹)/2 = 3/4`, whereas its squared distance to `y = v - v⁻¹/2 = 7/4` is `9/16`.
   - **Lean witness & repair**: `errata_lemma2_5p_counterexample` (`CycleSpaceFSCc.lean`); repaired in `kOrbit_parabolic_focus_directrix` (`OrbitsAndCycles.lean`).

2. **Remark 2.2(2) (`parabolic1.tex`, §2.2) — Sign of `z²` in cone specialization**
   - **Printed statement**: The hyperbolic orbit through `(0, 1)` is a section of the cone `x² + (y - 1)² + z² = 0` by `y = 0`.
   - **Discrepancy and repair**: The `t = 1` member of the cone family (2.7) is `x² + (y - 1)² - z² = 0`. The plane `y = 0` has empty intersection with `x² + (y - 1)² + z² = 0`, whereas `x² + (y - 1)² - z² = 0` meets `y = 0` along `z² - x² = 1` (e.g. `(0, 0, 1)`).
   - **Lean witness & repair**: `errata_remark2_7_2_counterexample` (`CycleSpaceFSCc.lean`); repaired in `coneSection_kOrbit` (`OrbitsAndCycles.lean`).

3. **Remark 2.3(1) (`parabolic1.tex`, §2.2) — `(1, 0)`-entry sign of `e₁`-fix-subgroup matrices**
   - **Printed statement**: Matrices fixing `e₁` are uniformly written `[[a, -σ e₀ b], [-e₀ b, a]]` with `a² - σ b² = 1`.
   - **Discrepancy and repair**: Under the Clifford realization `[[a, b e₀], [-c e₀, d]]` (`sl2ToClifford`), a matrix with `(1, 0)`-entry `-e₀ b` has underlying scalar matrix `[[a, -σ b], [b, a]]` of determinant `a² + σ b²`, not `a² - σ b² = 1` (at `σ = -1, a = 0, b = 1`, `[[0, 1], [1, 0]]` has determinant `-1`). The `SL(2, R)` element `[[a, -σ b], [-b, a]]` (`a² - σ b² = 1`) maps to `[[a, -σ b e₀], [+b e₀, a]]`.
   - **Lean witness & repair**: `errata_remark2_9_1_counterexample` (`CycleSpaceFSCc.lean`); repaired in `moebiusAct_fixSubgroupMat_orbit` (`OrbitsAndCycles.lean`).

4. **§2.3(e) after Definition 2.1 (`parabolic1.tex`, §2.3) — Elliptic cycle squared radius**
   - **Printed statement**: Elliptic cycles `k(u² + v²) - 2 l u - 2 n v + m = 0` have squared radius `m - (l² + n²)/k`.
   - **Discrepancy and repair**: Completing the square yields squared radius `(l² + n² - k m) / k²`. For `c = ⟨2, 0, 0, -2⟩` (the unit circle `2(u² + v²) - 2 = 0` through `(1, 0)`), `(l² + n² - k m) / k² = 1` while `m - (l² + n²)/k = -2`.
   - **Lean witness & repair**: `errata_section2_3e_radius_counterexample` (`CycleSpaceFSCc.lean`); repaired in `cycleRadiusSq_eq` and `cycleQuadric_eph_radiusSq` (`MetricsConformality.lean`).

---

### Section 3: Cycle Space and First Invariants (`CycleSpaceFSCc.lean`)

5. **Lemma 3.1 (`parabolic1.tex`, §3.2) — Conjugation order on zero-radius cycles**
   - **Printed statement**: `g⁻¹ Z(y) g` is the zero-radius cycle `Z(g · y)` centred at `g · y`.
   - **Discrepancy and repair**: Since `SL(2, R)` acts via `C ↦ g C g⁻¹` (Proposition 3.1), `g⁻¹ Z(y) g` corresponds to `g⁻¹ · y` rather than `g · y`. For `g = subgroupN 1` and `p = (0, 0)`, `g · p = (1, 0)` whereas `g⁻¹ Z(p) g = Z(-1, 0)`, which is not a scalar multiple of `Z(1, 0)`.
   - **Lean witness & repair**: `errata_lemma3_14_inv_conj_counterexample`; repaired in `transformCycleCoeffs_zeroRadiusCycle` and `sl2ToClifford_conj_zeroRadiusCycle` (`CycleSpaceFSCc.lean`).

---

### Section 4: Orthogonality, Inversions, and Focal Orthogonality (`OrthogonalityAndInversions.lean`, `FocalOrthogonality.lean`)

6. **Lemma 4.3 (`parabolic1.tex`, §4.1) — Zero-radius orthogonality equation and signature hypothesis**
   - **Printed statement**: A cycle `(k, l, n, m)` is `σ_c`-orthogonal to `Z(u, v)` if `k(u² k - σ v²) - 2(l u + n σ_c v) + m = 0`, i.e., its `σ`-implementation passes through `(u, σ_c v)`.
   - **Discrepancy and repair**: The printed orthogonality equation contains an extra factor `k` on `u²` (`u² k`) and a reversed sign `-σ v²` (`u² k - σ v²` in place of `u² - σ v²` when `σ = -1, σ_c = -1` at `c = ⟨2, 0, 1, -2⟩, p = (1, 1)`). Moreover, incidence at the `σ_c`-centre `(u, σ_c v)` coincides with `σ_c`-orthogonality to `Z^σ(u, v)` iff `σ * σ_c² = σ` (at `σ = 1, σ_c = 0`, `c = ⟨1, 0, 0, 0⟩` passes through `(0, 0)` while failing `0`-orthogonality to `Z¹(0, 1)`).
   - **Lean witness & repair**: `errata_lemma4_5_counterexample`; repaired in `isCycleOrthogonal_zeroRadiusCycle_iff` and `isCycleOrthogonal_zeroRadiusCycle_iff_center` (`OrthogonalityAndInversions.lean`).

7. **Proposition 4.2 (`parabolic1.tex`, §4.1) — Ghost cycle determinant parameter and tangent-line centre**
   - **Printed statement**: Condition (2) defines `det(Ĉ_σ¹) = det(C_σ^{χ(σ_c)})` using the Heaviside function `χ(σ_c)` (`χ(0) = 1`), and conclusion (3) states that tangents to `c'` at intersections with `Ĉ` pass through the `σ`-centre of `Ĉ`.
   - **Discrepancy and repair**: (i) Using `χ(0) = 1` instead of `σ_c` makes the determinant condition fail when `σ_c = 0` (`σ = -1, c = ⟨1, 0, 1, 0⟩`: a `k`-normalized cycle with `(-1)`-centre `(0, 0)` and `(-1)`-determinant matching `C¹_{-1}` equals `⟨1, 0, 0, -1⟩`, which has no common roots with `c` at `u = 0`). (ii) At `σ = 0, σ_c = -1` (`c = ⟨1, 0, 1, 0⟩`, `c' = ⟨1, -1, 1, 2⟩`, `p₀ = (0, 1)`), the tangent to `c'` passes through `cycleCenter σ_c c = (0, 1)` (`cycleCenter (-1) c`), whereas `cycleCenter 0 (ghostCycle 0 (-1) c) = (0, 0)` does not lie on that tangent.
   - **Lean witness & repair**: `errata_prop4_9_counterexample`; repaired in `ghostCycle_defining_properties` and `ghostCycle_tangent_passes_center` (`OrthogonalityAndInversions.lean`).

8. **Proposition 4.3 (`parabolic1.tex`, §4.2) — Inversion matrix and parameter sign**
   - **Printed statement**: For `σ_c`-orthogonal cycles `c, c'`, `c'` is preserved by the Möbius matrix `[[l e₀ + s n e₁, m], [k, l e₀ + s n e₁]]` (printed with `+` in the `(2, 2)` entry and implicit `s = 1`).
   - **Discrepancy and repair**: The cycle FSCc matrix has `-(l e₀ + s n e₁)` in the `(2, 2)` entry, and `cycleFracAct` preserves `σ_c`-orthogonal cycles `c'` when `s = -σ_c` (not `s = +1`). At `σ = 1, σ_c = 1`, `c = ⟨1, 0, 1, 2⟩` and `c' = ⟨1, 0, 1, -4⟩` are `1`-orthogonal and `(2, 0)` lies on `c'`; `cycleFracAct 1 (-1) c (2, 0) = (-4/3, -2/3)` lies on `c'`, whereas `cycleFracAct 1 1 c (2, 0) = (-4/3, 2/3)` does not.
   - **Lean witness & repair**: `errata_prop4_14_counterexample`; repaired in `cycleQuadric_cycleFracAct_master_identity` and `isCycleOrthogonal_inversion_invariance` (`OrthogonalityAndInversions.lean`).

9. **Lemma 4.5 (`parabolic1.tex`, §4.2) — Radicand sign in cycle square root**
   - **Printed statement**: For `σ_c ≠ 0`, `c̃ = (k, l, n ± √(det C_{σ_c}^σ), m)` conjugates `c` to the real axis `R`.
   - **Discrepancy and repair**: The matrix equation `C̃ C C̃ = r R` holds when the shift is `±√(-σ_c det C_{σ_c}^1)`. At `σ_c = 1` and `c = ⟨1, 0, 0, -1⟩`, `det = +1 > 0`, and using `n + √det = 1` yields `c_bad = ⟨1, 0, 1, -1⟩` whose `1`-centre `(0, -1)` does not lie on `c` and which fails to conjugate `R` to a multiple of `c`.
   - **Lean witness & repair**: `errata_lemma4_16_counterexample`; repaired in `realLineConjCycle_properties` (`OrthogonalityAndInversions.lean`).

10. **Proposition 4.5 (`parabolic1.tex`, §4.2) — Constant term in Yaglom's parabolic inversion decomposition**
    - **Printed statement**: Yaglom's parabolic inversion of the second kind `(u, v) ↦ (u, 2(k(u - l)² + m) - v)` decomposes into inversions in `u² - 2 l u - 4 m v - m/k = 0`, `u² - 2 l u - m/k = 0`, and the real line.
    - **Discrepancy and repair**: Expanding `k(u - l)²` shifts the constant term from `-m/k` to `l² + m/k` (matching `⟨1, l, 2 m, l² + m/k⟩` and `⟨1, l, 0, l² + m/k⟩` in the parabolic cycle notation `k u² - 2 l u - 2 n v + m = 0`). At `k = 1, l = 0, m = 1, p = (2, 0)`, `yaglomInversion2nd` gives `(2, 10)` while every ordering using constant term `-m/k = -1` gives `(2, ±6)` (and at `k = 1, l = 1, m = -1, p = (2, 0)`, `-m/k = 1` yields a zero inversion denominator).
    - **Lean witness & repair**: `errata_prop4_17_counterexample`; repaired in `yaglomInversion2nd_eq_comp_three` (`OrthogonalityAndInversions.lean`).

11. **Lemma 4.6(1) (`parabolic1.tex`, §4.3) — `(2, 1)`-entry sign and `SL(2, ℝ)` determinant condition for self-adjoint cycle inversion**
    - **Printed statement**: When `s * det(C_{s₁}) ≠ 0` and `s₁ n = 0`, inversion in `c = (k, l, n, m)` equals the composition of `SL(2, ℝ)`-action by `[[l, -m e₀], [k e₀, -l]]` and reflection in the real line.
    - **Discrepancy and repair**: Under `sl2ToClifford` (`[[a, b e₀], [-c e₀, d]]`), the printed matrix `[[l, -m e₀], [k e₀, -l]]` corresponds to the scalar matrix `[[l, -m], [-k, -l]]` of determinant `-(l² + m k)`, which vanishes at `c₁ = ⟨1, 1, 0, -1⟩` despite `cycleDet (-1) 1 c₁ = 2 ≠ 0`, and at `c₂ = ⟨1, 1, 0, 0⟩, p = (2, 0)` has determinant `-1 ≠ 1` and maps `(2, 0)` to `(-2/3, 0)` instead of `cycleFracAct (-1) 1 c₂ (2, 0) = (2, 0)`. Replacing `+k e₀` with `-k e₀` yields `cycleRepGL2 c = [[l, -m], [k, -l]]` of determinant `m k - l² = -cycleDet σ_c 1 c`; this factors every `s₁ n = 0` inversion as real-axis reflection followed by a `GL(2)` Möbius map, and normalizes into `SL(2, ℝ)` specifically when `0 < m k - l²` (for `c₃ = ⟨1, 0, 0, -1⟩`, `(cycleRepGL2 c₃).det = -1 < 0`, so no real scalar multiple lies in `SL(2, ℝ)`).
    - **Lean witness & repair**: `errata_lemma4_22_1_counterexample`; repaired in `cycleFracAct_and_conj_factorization_of_s1_n_eq_zero` (`FocalOrthogonality.lean`).

12. **Proposition 4.6 (`parabolic1.tex`, §4.3) — Sign of `e₁² n²` and inner-product parameter in focal orthogonality**
    - **Printed statement**: Focal orthogonality of `C_p^s` to `C̃_p^s` is given by `ñ(l² - e₁² n² - m k) + m̃ n k - 2 l̃ n l + k̃ m n = 0` or `ñ det(C_{σ_c}^s) + n ⟨C_p^s, C̃_p^s⟩ = 0`.
    - **Discrepancy and repair**: For `σ_c ≠ 0` and `s² = 1`, the `(2, 1)`-conjugation entry gives `ñ(l² + σ_c n² - m k) + m̃ n k - 2 l̃ n l + k̃ m n = 0`, equivalently `ñ det(C_{σ_c}^1) + n ⟨C_{σ_c}^1, C̃_{σ_c}^1⟩ = 0` (using the `σ_c`-inner product, not the parabolic `σ_c = 0` inner product). At `σ_c = 1, s = 1`, `c = ⟨1, 0, 1, 0⟩`, `c̃ = ⟨0, 0, 1, -1⟩`, `IsFocalOrthogonal 1 1 1 c c̃` holds while both printed expressions evaluate to `-2`.
    - **Lean witness & repair**: `errata_prop4_23_counterexample`; repaired in `isFocalOrthogonal_iff_poly_and_invariants` (`FocalOrthogonality.lean`).

13. **Proposition 4.7(2) (`parabolic1.tex`, §4.3) — Sign of focus parameter for the f-ghost cycle**
    - **Printed statement**: The `χ(σ)`-centre of the f-ghost cycle `C^{χ(σ)}_{σ_c} R^{σ_c}_{σ_c} C^{χ(σ)}_{σ_c}` coincides with the `σ_c`-focus of `c`.
    - **Discrepancy and repair**: Direct evaluation gives `(l/k, (l² - σ_c n² - m k)/(2 n k)) = cycleFocus (-σ_c) c`, i.e. the `(-σ_c)`-focus of `c`. At `σ = -1, σ_c = -1`, `c = ⟨1, 0, 1, 0⟩`, `cycleCenter 1 (fGhostCycle (-1) (-1) c) = (0, 1/2) = cycleFocus 1 c ≠ (0, -1/2) = cycleFocus (-1) c`, and the f-orthogonal line `L = ⟨0, 0, 1, 1⟩` passes through `(0, 1/2)` rather than `(0, -1/2)`.
    - **Lean witness & repair**: `errata_prop4_24_counterexample`; repaired in `fGhostCycle_properties` (`FocalOrthogonality.lean`).

---

### Section 5: Metric Properties, Conformality, and Perpendicularity (`MetricsConformality.lean`, `ArcLengthPerpendicularity.lean`, `Perpendicularity.lean`)

14. **Proof of Lemma 5.3 (`parabolic1.tex`, §5.1) — Extraneous `σ_r` factor in `m`**
    - **Printed statement**: The parabola with `σ_r`-focus `(u, v)` passing through `(u', v')` has `m = 2 σ_r p v' - u'² + 2 u u' + σ v'²`.
    - **Discrepancy and repair**: Matching `cycleFocus σ_r ⟨1, u, p, m⟩ = (u, v)` and incidence at `(u', v')` gives `m = 2 p v' - u'² + 2 u u' + σ v'²` (without the extra `σ_r` factor on `2 p v'`). At `σ = 1, σ_r = -1`, `y = (0, 1)`, `y' = (2, 3)`, `p = 5`, the printed `m` fails incidence at `(2, 3)`.
    - **Lean witness & repair**: `errata_lemma5_10_proof_m_counterexample`; repaired in `cycleFromFocus_characterization` (`MetricsConformality.lean`).

15. **Remark 5.4(3) (`parabolic1.tex`, §5.1) — Sign of `(v - v')` in parabolic distance**
    - **Printed statement**: The parabolic distance satisfies `d²(y, y') = p² + 2(v - v')p`.
    - **Discrepancy and repair**: Since `p² + 2(v' - v)p = (u' - u)²`, the linear term is `+2(v' - v)p`. At `y = (0, 1), y' = (2, 2)`, `parabolicDistSq y y' = 4` whereas `p² + 2(1 - 2)p ≠ 4` for both signs of `p = ±√5 - 1`.
    - **Lean witness & repair**: `errata_rem5_11_3_counterexample`; repaired in `parabolicDistSq_eq_focalParam` (`MetricsConformality.lean`).

16. **Proposition 5.1(2) (`parabolic1.tex`, §5.2) — Unconditional conformality of `l_{c_{σ_c}}`**
    - **Printed statement**: Lengths from centres are `SL(2, R)`-conformal for all combinations of `σ, σ_c, σ_r`.
    - **Discrepancy and repair**: Taking `t → 0` along `y + t w` yields a direction-independent limit (`1 / D²` when `2 σ_r - σ - σ_c ≠ 0` and `(w₁² - σ w₂²) / D²` reduces cleanly at `σ_r = σ, σ_c = σ`) iff `2 * σ_r - σ - σ_c ≠ 0 ∨ (σ_r = σ ∧ σ_c = σ)`. When `2 * σ_r - σ - σ_c = 0` with `σ_r ≠ σ` — in particular for `(-1, 0, 1)` and `(1, 0, -1)` — `lengthFromCenterSq` reduces to `2 (σ_r - σ) v (v' - v)` and fails `SL(2, ℝ)`-conformality.
    - **Lean witness & repair**: `errata_prop5_13_2_counterexample`; repaired in `isSL2ConformalSq_lengthFromCenterSq_iff` (`MetricsConformality.lean`).

17. **Proposition 5.1(3) (`parabolic1.tex`, §5.2) — Conformality of `l_{f_{σ_c}}` for all `σ_r ≠ 0`**
    - **Printed statement**: Lengths from foci are `SL(2, R)`-conformal for `σ_r ≠ 0` and any combination of `σ` and `σ_c`.
    - **Discrepancy and repair**: Across `σ ∈ {-1, 0, 1}`, `σ_r² = 1`, and `sign² = 1`, `lengthFromFocusSq` is `SL(2, ℝ)`-conformal iff `σ * σ_r = -1 ∧ (σ_c ≠ 3 * σ_r ∨ sign = 1)`: (i) when `σ * σ_r = 1`, the focal radicand `σ_r(u' - u)² + (v' - v)² - σ σ_r v'²` converges to `-v² < 0` as `y' → y` (`focalParam_radicand_neg_of_mul_eq_one`), so `lengthFromFocusSq` fails conformality (`not_isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_one`); (ii) when `σ = 0` (`not_isSL2ConformalSq_lengthFromFocusSq_parabolic`), for `σ_r = 1` the directional ratio under `g = subgroupN' (-1)` at `y = (0, 1)` along `(1, 0)` has unequal one-sided limits (`2 + √5` as `t → 0⁺` vs. `√5 - 2` as `t → 0⁻` at `(σ_c, sign) = (-1, 1)`), while for `σ_r = -1` the ratio along `(1, 1)` tends to `-1 < 0`; and (iii) when `σ * σ_r = -1`, `σ_c = 3 * σ_r`, and `sign = -1`, the leading constant term vanishes and the ratio tends to `0` (`not_isSL2ConformalSq_lengthFromFocusSq_exceptional`).
    - **Lean witness & repair**: `errata_prop5_13_3_counterexample` and `focalParam_radicand_neg_of_mul_eq_one` (`ArcLengthPerpendicularity.lean`); `not_isSL2ConformalSq_lengthFromFocusSq_parabolic`, `not_isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_one`, `not_isSL2ConformalSq_lengthFromFocusSq_exceptional`, and sharp `isSL2ConformalSq_lengthFromFocusSq_iff` (`MetricsConformality.lean`).

18. **Lemma 5.6 (`parabolic1.tex`, §5.3) — Signature sign and argument order in focal orthogonality**
    - **Printed statement**: If `AB` is `l_{f_s}`-perpendicular to `CD`, then the flat line cycle `AB` is `s`-focally orthogonal to the cycle `c` with focus at `A` passing through `B` (`flatLineCycle A B ⊥_f c` with signature `s`).
    - **Discrepancy and repair**: For `σ_r² = 1` and `c = cycleFromFocus σ A B p` (`p = focalParam σ σ_r sign A B`), local-extremum perpendicularity and tangency at `B` correspond to `IsFocalOrthogonal (-σ_r) 1 1 c (flatLineCycle A B)` (with `c` first and negated signature `-σ_r`), rather than `σ_r` or the reversed order `(flatLineCycle A B, c)`. At `σ = 0, σ_r = 1, σ_c = 1, sign = 1`, `A = (0, 1)`, `B = (3, 5)`, `p = 1`, `L = flatLineCycle A B`, and `w = (-1, -3)`, all incidence, focus, tangency, and `IsLocalExtrPerp` conditions hold along with `IsFocalOrthogonal (-1) 1 1 c L`, while `IsFocalOrthogonal 1 1 1 c L`, `IsFocalOrthogonal 1 1 1 L c`, and `IsFocalOrthogonal (-1) 1 1 L c` all fail. (In the parabolic `σ_r = 0` case, `IsFocalOrthogonal 0 1 1 c L` holds directly.)
    - **Lean witness & repair**: `errata_lemma5_20_focal_counterexample`; repaired in `isPerpendicular_lengthFromFocusSq_and_focalOrthogonal` (`Perpendicularity.lean`).

19. **Lemma 5.7(1) (`parabolic1.tex`, §5.3) — Un-negated perpendicularity vector and reduction sign**
    - **Printed statement**: `d`-perpendicularity to `AB` in the elliptic/hyperbolic case is a multiple of `(σ(v - v')³ - (u - u')²(v + v'(1 - 2 σ σ_c)), σ_c(u - u')³ - (u - u')(v - v')(-2 v' + (v + v') σ_c σ))`, reducing to `(v - v', σ(u - u'))` when `σ σ_c = 1`.
    - **Discrepancy and repair**: Differentiating `ephDistSq` requires negating the first coordinate, giving `ephPerpVec σ σ_c A B = (-K₁, K₂)` (reducing to `(((u - u')² - σ(v - v')²) (v - v'), ((u - u')² - σ(v - v')²) σ_c(u - u'))` when `σ σ_c = 1`, which preserves signs cleanly under `(v - v', σ(u - u'))` since `-(v - v')` vs `+(v - v')` matches `(-(σ(v - v')³ - ...), ...)`). Without negating `K₁`, `(K₁, K₂)` fails both `IsPerpendicular` and `IsLocalExtrPerp` at `(-1, -1)` (`A = (0, 1), B = (1, 2)`) and `(1, -1)` (`A = (0, 2), B = (3, 1)`).
    - **Lean witness & repair**: `errata_lemma5_21_1_counterexample`; repaired in `ephPerpVec`, `ephPerpVec_of_mul_eq_one`, and `isPerpendicular_ephDistSq_iff` (`Perpendicularity.lean`).

20. **Lemma 5.7(1) (`parabolic1.tex`, §5.3) — Stationary inflection point vs. local extremum (`IsLocalExtrPerp`)**
    - **Printed statement**: Multiples of the explicit vector in Lemma 5.7(1) are `d`-perpendicular to `AB` in the local-extremum sense of §5.3 (`IsLocalExtrPerp`).
    - **Discrepancy and repair**: While `ephPerpVec` satisfies first-order perpendicularity (`IsPerpendicular`) whenever `D ≠ 0`, and achieves a local extremum (`IsLocalExtrPerp`) whenever `σ * σ_c = 1` (`isLocalExtrPerp_ephDistSq_of_mul_eq_one`) or the second directional derivative at `0` is nonzero (`isLocalExtrPerp_of_hasDerivAt_second`), in mixed-signature cases `IsPerpendicular` can hold at a strict cubic inflection point where `IsLocalExtrPerp` fails. For `σ = 1, σ_c = 0`, `A = (0, 1)`, `B = (1/6, 3/2)`, and `w = ephPerpVec 1 0 A B = (7/36, 1/4)`, the upper half-plane, nonzero denominator `D = -1/4 ≠ 0`, nonzero `ephPencilFactor`, and `IsPerpendicular` hold, while `ephDistSq 1 0 A (B + t • w) - ephDistSq 1 0 A B = 32 t³ / (81 (t + 2)²)` changes sign across `t = 0`, refuting `IsLocalExtrPerp`.
    - **Lean witness & repair**: `errata_lemma5_21_1_localExtr_counterexample`; repaired in `isPerpendicular_ephDistSq_iff`, `isLocalExtrPerp_ephDistSq_of_mul_eq_one`, and `isLocalExtrPerp_of_hasDerivAt_second` (`Perpendicularity.lean`).

21. **Lemma 5.7(3) (`parabolic1.tex`, §5.3) — Sign reversal in `l_{c_{σ_c}}`-perpendicular vector**
    - **Printed statement**: `l_{c_{σ_c}}`-perpendicularity to `AB` is a multiple of `(σ v' - σ_r v, u - u')`.
    - **Discrepancy and repair**: Differentiating `(u - u')² - σ(v - v')² + 2 σ_r v v' - σ_c v²` at `B` gives perpendicular vectors `(σ_r v - σ v', u - u')` (both in `IsLocalExtrPerp` and `IsPerpendicular`). At `σ = σ_r = σ_c = -1`, `A = (0, 1), B = (1, 2)`, `(σ v' - σ_r v, u - u')` fails both `IsPerpendicular` and `IsLocalExtrPerp`.
    - **Lean witness & repair**: `errata_lemma5_21_3_counterexample`; repaired in `isPerpendicular_lengthFromCenterSq_explicit` (`Perpendicularity.lean`).

22. **Lemma 5.7(4) (`parabolic1.tex`, §5.3) — Sign of first coordinate in `l_{f_{σ_c}}`-perpendicularity**
    - **Printed statement**: `l_{f_{σ_c}}`-perpendicularity to `AB` is a multiple of `(σ v' + p, u - u')`.
    - **Discrepancy and repair**: The directional derivative vanishes along multiples of `(-(σ v' + p), u - u')` (yielding both `IsLocalExtrPerp` and `IsPerpendicular` under the non-degenerate factor condition). At `σ = 0`, both `σ_r = 0` (`A = (0, 1), B = (2, 2)`) and `σ_r = 1` (`A = (0, 1), B = (3, 5)`) refute `(σ v' + p, u - u')`.
    - **Lean witness & repair**: `errata_lemma5_21_4_counterexample`; repaired in `isPerpendicular_lengthFromFocusSq_explicit` (`Perpendicularity.lean`).

23. **Lemma 5.8(p) (`parabolic1.tex`, §5.3) — Swapped vectors in parabolic Euclidean angle bisection**
    - **Printed statement**: In the parabolic case (`σ = 0`), `l_{f_s}`-perpendicularity for `s = 1` (`AB ⊥ CD`, `AB = (u, v)`, `CD = (u', v')`) means that `AB` bisects the angle between `CD` and the vertical direction `(0, 1)`, or analytically `u' u - v' (√(u² + v²) - v) = 0`.
    - **Discrepancy and repair**: The analytic formula `u' u - v' (√(u² + v²) - v) = 0` is equivalent to `(u' u + v' v) / √(u² + v²) = v'`, which expresses that `CD = (u', v')` (not `AB`) bisects the Euclidean angle between `AB = (u, v)` and the vertical direction `(0, 1)`. At `A = (0, 1)`, `AB = (1, 0)`, and `CD = (1, 1)`, `CD` is `l_{f_1}`-perpendicular (`IsLocalExtrPerp`) to `AB` and bisects the angle between `(1, 0)` and `(0, 1)` (`(1·1 + 1·0)/√1 = 1`), whereas `AB` does not bisect the angle between `CD` and `(0, 1)` (`(1·1 + 0·1)/√2 ≠ 0`).
    - **Lean witness & repair**: `errata_lemma5_22p_counterexample`; repaired in `isPerpendicular_parabolic_focus` (`Perpendicularity.lean`).

24. **Lemma 5.8(h) (`parabolic1.tex`, §5.3) — Cycle signature `σ_c = -1` vs `σ_c = 1` in hyperbolic perpendicularity**
    - **Printed statement**: In the hyperbolic case (`σ = 1`), `d`-perpendicularity for `σ_c = -1` reduces analytically to `u' u - v' v = 0`.
    - **Discrepancy and repair**: `u' u - v' v = 0` characterizes `d`-perpendicularity (both `IsPerpendicular` and `IsLocalExtrPerp`) and angle bisection by `u = ±v` in the hyperbolic same-signature case `σ = 1, σ_c = 1` (`ephDistSq 1 1`), not `σ_c = -1`. With `σ = 1, σ_c = -1`, `u' u - v' v = 0` (`u = 2, v = 1, u' = 1, v' = 2`) fails both `IsPerpendicular` and `IsLocalExtrPerp` at `A = (0, 1), B = (2, 2)` and `A = (0, 0), B = (2, 1)`.
    - **Lean witness & repair**: `errata_lemma5_22h_counterexample`; repaired in `isPerpendicular_hyperbolic_same_sig` (`Perpendicularity.lean`).

---

### Section 6: Infinitesimal Scale and Directional Focal Factors (`InfinitesimalCycles.lean`, `ArcLengthPerpendicularity.lean`)

25. **Proposition 6.1 (`parabolic1.tex`, §6.2) — Point-space signature restriction for infinitesimal conformality**
    - **Printed statement**: `SL(2, R)`-action is infinitesimally conformal with respect to length from focus for all combinations of `σ`, `σ_c`, and `σ_r`.
    - **Discrepancy and repair**: `infCycle` has `σ_r`-focus `(u₀, v₀)` and `σ_c`-determinant `-ε²`, independent of `σ`, whereas `moebiusAct σ g` depends on `σ`. For `σ = -1` (`g = subgroupN' (-1)`) and `σ = 1` (`g = subgroupN' (-1/2)`) at `(0, 1)`, the image cycle's focus stays infinitely close to `(0, 1)` while `moebiusAct σ g (0, 1)` moves to `(1/2, 1/2)` and `(-2/3, 4/3)` respectively. Infinitesimal conformality of `infCycle` holds iff `σ = 0`.
    - **Lean witness & repair**: `errata_prop6_8_nonparabolic_counterexample`; repaired in `isSL2InfinitesimallyConformalFocus_iff` (`InfinitesimalCycles.lean`).

26. **§6.2 directional focal-length factor (`parabolic1.tex`, §6.2) — Directional focal-length limit formula**
    - **Printed statement**: `lim_{t → 0} d(g·y₀, g·(y₀ + t y)) / d(y₀, y₀ + t y) = 1 / ((d + c u₀)² + σ c² v₀² - 2 K c v₀ (d + c u₀))`, where `K = u / v`.
    - **Discrepancy and repair**: For the parabolic `l_{f_p}` (`σ = 0, σ_r = 0`) at `g = subgroupA 2 * subgroupN' (5/8)` (`c = -5/4, d = 2`), `y₀ = (0, 1)`, `y = (1, 1)` (`K = 1`), the printed expression equals `1/9`, whereas the squared-length ratio converges to `1/36` and its square root to `1/6`. Setting `P = d + c u₀`, the true `σ = 0` limit is `1 / (|P| * √|P² - 2 K c v₀ P|)` (and `1 / (P² * (P² - 2 K c v₀ P))` for the squared ratio), whereas in the non-parabolic regime (`σ ≠ 0, σ_c ≠ 0, σ_r = 0`) the unsquared ratio converges to `1 / |P² + σ c² v₀² - 2 K c v₀ P|`.
    - **Lean witness & repair**: `errata_eq_focal_length_factor_counterexample`; repaired in `directionalFocalLengthFactor_parabolic` and `directionalFocalLengthFactor_nonparabolic` (`ArcLengthPerpendicularity.lean`).

---

### Section 8: Cayley Transforms (`GlobalCayley.lean`, `ParabolicCayleyInfinitesimal.lean`)

27. **§8.1 hyperbolic Cayley conjugation (`parabolic1.tex`, §8.1) — Hyperbolic Cayley conjugation signs**
    - **Printed statement**: `g_C = (1/2) [[f, h], [h, f]]` with `f = a + d - (b + c) e₁ e₀` and `h = (d - a) e₁ + (b - c) e₀`.
    - **Discrepancy and repair**: Those signs compute `(1/2) C⁻¹ g C` rather than `g_C = (1/2) C g C⁻¹`; the forward conjugation `cayleyConjSL2 1 g` has `f = a + d + (b + c) e₁ e₀` and `h = (a - d) e₁ + (b - c) e₀`. For `g = subgroupN 1`, acting by the printed matrix on `cayleyAct 1 (0, 1) = (0, 0)` gives `(2/3, 1/3)` instead of `cayleyAct 1 (moebiusAct 1 g (0, 1)) = (2/3, -1/3)`.
    - **Lean witness & repair**: `errata_eq_cayley_hyp_counterexample`; repaired in `cayleyConjSL2_hyperbolic_eq` (`GlobalCayley.lean`).

28. **Lemma 8.2(2) (`parabolic1.tex`, §8.2) — Upper half-plane and real-axis image under `P_h` (`σ_c = 1`) for `l_{f_h}`**
    - **Printed statement**: For `σ_c ≠ 0`, `P_{σ_c}` maps `{v = 0}` onto `{l²_{f_h}((0, -1 - σ_c/4), ·) · (-σ_c) = 1}` and `{v > 0}` into `{· < 1}`.
    - **Discrepancy and repair**: For `σ_c² = 1`, the `= 1` boundary formula holds for all `u : ℝ` under the branch choice `sign = -σ_c` (`sign = -1` at `σ_c = 1`), whereas at `σ_c = 1` with `sign = 1` the point `(u, v) = (0, 0)` evaluates to `0 ≠ 1`. Moreover, for the upper half-plane `{v > 0}`, the `l²_{f_h} * (-σ_c) < 1` equivalence holds in `P_e` (`σ_c = -1`) but fails in `P_h` (`σ_c = 1`), where `(0, 1/4)` (`v > 0`) satisfies `l²_{f_h}((0, -5/4), P_1(0, 1/4)) * (-1) = 3/2 ≮ 1` under `sign = -1`.
    - **Lean witness & repair**: `errata_lemma8_2_2_counterexample`; repaired in `parabCayley_unitDisk_hFocus` (`GlobalCayley.lean`).

29. **Lemma 8.2(3) (`parabolic1.tex`, §8.2) — Upper half-plane inequality under `P_h` (`σ_c = 1`) for `l_{f_p}`**
    - **Printed statement**: `P_{σ_c}` maps `{v > 0}` into `{l²_{f_p}((0, -1), (u', v')) · (-σ_c) < 1}`.
    - **Discrepancy and repair**: This holds unconditionally for `P_e` (`σ_c = -1`), whereas for `P_h` (`σ_c = 1`) at `(2, 1)` (`v > 0`, below the parabola `v = u²`), `l²_{f_p}((0, -1), P_1(2, 1)) * (-1) = 4/3 ≮ 1`; for `σ_c = 1` and `v ≠ u²`, `l²_{f_p}((0, -1), P_1 p) * (-1) < 1` holds iff `u = 0 ∨ v < 0 ∨ u² < v`.
    - **Lean witness & repair**: `errata_lemma8_2_3_counterexample`; repaired in `parabCayley_unitDisk_pFocus` (`GlobalCayley.lean`).

30. **Lemma 8.5(e,h) (`parabolic1.tex`, §8.3) — Elliptic reflection matrix `m = 1` vs `m = σ_c`**
    - **Printed statement**: The cycle Cayley transform in the elliptic and hyperbolic cases conjugates by `Ĉ = [[± e₁, 1], [1, ∓ e₁]]` (i.e. `⟨1, 0, ±1, 1⟩`).
    - **Discrepancy and repair**: In the elliptic case (`σ_c = -1`), `⟨1, 0, ±1, 1⟩` has determinant `0` and its matrix squares to `0` (`l² - σ_c n² - k m = 0 - (-1)(1) - 1 = 0`), whereas the unit-cycle reflection `cayleyCycleHat σ_c (-1) = ⟨1, 0, -1, σ_c⟩` (`m = σ_c`) is non-degenerate with determinant `-2 σ_c` and implements `cayleyCycle` when composed with inversion in `⟨1, 0, 0, σ_c⟩`.
    - **Lean witness & repair**: `errata_lemma8_7eh_elliptic_zero_det`; repaired in `cayleyCycle_properties` (`ParabolicCayleyInfinitesimal.lean`).

31. **Lemma 8.5(p) (`parabolic1.tex`, §8.3) — `m`-coordinate shift in parabolic cycle Cayley transform**
    - **Printed statement**: In the parabolic case, `P_{σ_c}` maps `(k, l, n, m)` to `(k - 2 σ_c n, l, n, m + 2 σ_c n)`.
    - **Discrepancy and repair**: Under `(u', v') = (u, v - 1 - σ_c u²)`, the point-cycle incidence identity `Q(P_{σ_c} c, P_{σ_c}(u, v)) = Q(c, (u, v))` uniquely requires `(k - 2 σ_c n, l, n, m - 2 n)` (`-2 n` rather than `+2 σ_c n`). At `(0, 2)` on `c = ⟨0, 0, 1, 4⟩` (`-2 v + 4 = 0`), the printed transform fails incidence for both `σ_c = 0` and `σ_c = 1`.
    - **Lean witness & repair**: `errata_lemma8_7p_counterexample`; repaired in `parabCayleyCycle_properties` (`ParabolicCayleyInfinitesimal.lean`).

32. **Corollary 8.1 (`parabolic1.tex`, §8.3) — Focal-length factor of `2` and vertex ordinate in parabolic Cayley images of `A`- and `K`-orbits**
    - **Printed statement**: (1) `P_e` and `P_h` images of `A`-orbits have focal length `1/2` and vertices on `v = (-x² - 1)/2` and `v = (x² - 1)/2`; (2) `K`-orbits in `P_e` have focal length `< 1/2` and in `P_h` satisfy `1 / f > -2`.
    - **Discrepancy and repair**: By Definition 3.4, a parabola `k u² - 2 l u - 2 n v + m = 0` has focal length `n / (2 k)` (half the `n / k` convention). Under `focalLength`, `A`-orbit images have `|focalLength| = 1/4` (`|2 * focalLength| = 1/2`) and vertices `(±s/2, σ_c (±s/2)² - 1)` on `v = σ_c u² - 1` (the factor-`1/2` vertex formula `v = (σ_c u² - 1)/2` holds neither at `s = 0` nor at `s = 2`); `K`-orbit images satisfy `focalLength < 1/4` in `P_e` and `1 / focalLength = 4(t - 1) > -4` in `P_h` (e.g. `1 / focalLength = -3` at `t = 1/4`), corresponding to `2 * focalLength < 1/2` and `(2 * focalLength)⁻¹ > -2`.
    - **Lean witness & repair**: `errata_cor8_8_1_counterexample`; repaired in `parabCayley_aOrbits_properties` and `parabCayley_kOrbits_focalLength` (`ParabolicCayleyInfinitesimal.lean`).
