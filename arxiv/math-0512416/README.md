# Erlangen Program at Large--1: Geometry of Invariants (`arXiv:math/0512416`)

> This formalization is of v11 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Erlangen Program at Large--1: Geometry of Invariants*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2005 Vladimir V. Kisil (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/math/0512416 (`arXiv:math/0512416v11`, source file `parabolic1.tex`); DOI: https://doi.org/10.3842/SIGMA.2010.076; SIGMA 6 (2010), 076, 47 pages
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

This formalization covers all formalizable mathematical definitions, constructions, lemmas, propositions, corollaries, examples, conventions, and remarks of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416v11`; SIGMA 6 (2010), 076; compiled from `parabolic1.tex`) across Sections 2–8, completely proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- Section 1 (`parabolic1.tex:858–1106`) consists of historical commentary (Remarks 1.1–1.2) and an open-ended research question (`Problem 1.1` on higher-dimensional generalizations, `parabolic1.tex:1102`) rather than a theorem.
- Thirty-five statement discrepancies in `parabolic1.tex` (sign typos, missing parentheses, omitted `s₁²` / `Re` / `s² = 1` factors, degenerate `σ_c = 0` trace formulas, omitted signature or determinant hypotheses, local-extremum vs. critical-point distinctions, and factor-of-2 conventions), together with one domain disclosure for Proposition 4.1, are documented with compiling Lean counterexamples and sharp theorems in [Formalization Notes](#formalization-notes).
- Every declaration lies strictly inside `namespace Papers.arxiv_math_0512416`, built on `PaperLib.Algebra.QuadraticAlgebra.SplitComplex` (`SplitComplex R`) and Mathlib's `CliffordAlgebra`, `DualNumber`, `Matrix.SpecialLinearGroup`, `Projectivization`, `intervalIntegral`, and `Hyperreal` (`ℝ*`).

## Module Guide

All modules live under [`Papers/arxiv_math_0512416/`](Papers/arxiv_math_0512416/):

1. [`CliffordAlgebra.lean`](Papers/arxiv_math_0512416/CliffordAlgebra.lean) — §2.1: Binary quadratic form `ephForm`, elliptic/parabolic/hyperbolic Clifford algebras `EPHClifford R σ := CliffordAlgebra (ephForm R σ)`, 4D coordinate equivalence `ephCliffordAlgEquiv`, even subalgebra equivalences (`ℂ`, `DualNumber R`, `SplitComplex R`, and null-coordinate `R × R`), Clifford conjugation, norm, right quotient `cliffDiv`, and `planeVec`.
2. [`SL2Moebius.lean`](Papers/arxiv_math_0512416/SL2Moebius.lean) — §2.1–§2.2: Clifford matrix realization `sl2ToClifford` (`sl2ToCliffordHom`), Möbius transformation `moebiusAct` on `K × K`, complex specialization, denominator cocycle, `SL(2, R)` action law, and the explicit Iwasawa `A N K` decomposition.
3. [`OrbitsAndCycles.lean`](Papers/arxiv_math_0512416/OrbitsAndCycles.lean) — §2.2–§2.3: `A`, `N`, `K` orbits, vertex curvature `kOrbit_curvature_at_vertex`, coaxal elliptic circles `kOrbit_elliptic_circle_coaxal`, derived vector fields, right-angle cone sections, `e₁` fix-subgroups (`subgroupK`, `subgroupN'`, `subgroupA'`, `subgroupA''Flip`) with general orbits, generation of `SL(2, ℝ)`, `CycleCoeffs`, `cycleQuadric`, and `transformCycleCoeffs`.
4. [`CycleSpaceFSCc.lean`](Papers/arxiv_math_0512416/CycleSpaceFSCc.lean) — §2.2–§2.3, §3.1–§3.2, §4.1: Simultaneous cone generators and Remark 2.2 geometry (`remark2_2_vectorFields_on_realAxis`, `remark2_2_hyperbolic_min_focalLength`, `remark2_2_hyperbolic_inv_symmetry`), `σ̊`-centre `cycleCenter`, projective cycle space `ProjCycle K`, Schwerdtfeger–Fillmore–Springer–Cnops matrices `fscMatrix` and Kirillov matrices, cycle determinant, inner product, focus, focal length, zero-radius cycles, self-adjoint cycles, and `IsCycleOrthogonal`.
5. [`OrthogonalityAndInversions.lean`](Papers/arxiv_math_0512416/OrthogonalityAndInversions.lean) — §4.1–§4.2: Orthogonality radical and `(C^⊥)^⊥`, zero-radius incidence, point-space extrapolation (`projCycle_intertwines_orthogonality_at`, `projCycle_intertwines_orthogonality`), uniqueness of orthogonality-preserving projective maps agreeing on zero-radius cycles (`projCycle_map_ext_of_zeroRadiusCycle`), `ghostCycle`, `cycleFracAct` and `cycleConjCoeffs`, cycle inversions, and reflections (including Yaglom's parabolic inversion of the second kind).
6. [`FocalOrthogonality.lean`](Papers/arxiv_math_0512416/FocalOrthogonality.lean) — §4.3: `IsFocalOrthogonal`, matrix-trace characterization, non-symmetry, `SL(2, R)`-invariance, `GL(2)` / `SL(2, ℝ)` factorization of self-adjoint cycle inversions (`gl2ToClifford`, `gl2MobiusAct`, `cycleRepGL2`, `cycleFracAct_and_conj_factorization_of_s1_n_eq_zero`), repaired polynomial/invariant criteria, and `fGhostCycle`.
7. [`MetricsConformality.lean`](Papers/arxiv_math_0512416/MetricsConformality.lean) — §5.1–§5.2: `cycleRadiusSq`, `cycleDiameterSq`, variational distance `ephDistSq` and `parabolicDistSq`, directed lengths `lengthFromCenterSq` and `lengthFromFocusSq`, Jacobian `moebiusDerivVec`, `IsSL2ConformalSq`, and EPH conformality characterizations (`isSL2ConformalSq_ephDistSq_iff`, `isSL2ConformalSq_lengthFromCenterSq_iff`, and real-domain `σ * σ_r ≠ 1` `isSL2ConformalSq_lengthFromFocusSq_iff`).
8. [`ArcLengthPerpendicularity.lean`](Papers/arxiv_math_0512416/ArcLengthPerpendicularity.lean) — §5.2 & §6.2: Real-domain and complex-valued focal conformality (`isSL2RealFocalConformal_iff`, `isSL2ComplexFocalConformal_of_mul_eq_one`), parabolic unit cycles (`remark5_5_parabolic_unit_cycles`), vertical parabolic conformality as `v' → +∞`, directional `t → 0` focal-length factors (`directionalFocalLengthFactor_parabolic`, `directionalFocalLengthFactor_nonparabolic`), and invariant curve arc-length `arcLengthEPH` (including along zero-radius parabolic arcs).
9. [`Perpendicularity.lean`](Papers/arxiv_math_0512416/Perpendicularity.lean) — §5.3: Local-extremum (`IsLocalExtrPerp`) and first-order (`IsPerpendicular`) perpendicularity, `flatLineCycle`, tangency and `(f-)`orthogonality connections, explicit perpendicular vectors across all four metric families (plus the second-derivative sufficiency test and mixed-signature inflection witness), and elliptic/parabolic/hyperbolic Euclidean angle-bisection specializations.
10. [`InfinitesimalCycles.lean`](Papers/arxiv_math_0512416/InfinitesimalCycles.lean) — §6.1–§6.2: Non-Archimedean formalization over Mathlib's `Hyperreal` (`ℝ*`, `Hyperreal.epsilon`), `IsInfinitesimalRadiusCycle`, `infCycle`, infinitesimal-scale invariance and `(f-)`orthogonality, sharp `σ = 0` infinitesimal conformality equivalence, and dual-number `ε`-truncation.
11. [`GlobalCayley.lean`](Papers/arxiv_math_0512416/GlobalCayley.lean) — §7.1–§8.2: Compactification at `zeroRadiusCycleInf`, stereographic projection on constant-curvature quadrics, two-sheeted hyperbolic double cover `HypDoubleCover`, elliptic and hyperbolic Cayley transforms (`SU(1, 1)` bridge and `hypCayleyConjAct` conformal invariance of `hypConformalDisk`/`hypConformalCircle`), and parabolic Cayley transforms `P_{σ_c}` on points and orbits.
12. [`ParabolicCayleyInfinitesimal.lean`](Papers/arxiv_math_0512416/ParabolicCayleyInfinitesimal.lean) — §8.3: Cycle Cayley extensions (`cayleyCycle`, `parabCayleyCycle`), `A`- and `K`-orbit parabolic Cayley geometry (`parabCayley_aOrbits_properties`, `parabCayley_kOrbits_focalLength`), invariance of infinitesimal-radius cycles and foci up to `O(ε²)`, focal-orthogonality equivalence for infinitesimal cycles under `P_{σ_c}`, and generic non-infinitesimal counterexamples.

## Building and Checking

```bash
lake build
for mod in CliffordAlgebra SL2Moebius OrbitsAndCycles CycleSpaceFSCc \
    OrthogonalityAndInversions FocalOrthogonality MetricsConformality \
    ArcLengthPerpendicularity Perpendicularity InfinitesimalCycles \
    GlobalCayley ParabolicCayleyInfinitesimal; do
  lake exe axioms --module "Papers.arxiv_math_0512416.$mod"
done
```

## Correspondence Table

Every compiled item of `parabolic1.tex` (103 numbered statements across Sections 1–8) is indexed below against its formalization in `Papers/arxiv_math_0512416/`:

| Source Item | Location (`parabolic1.tex`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Remark 1.1 | `parabolic1.tex:988` | Historical commentary on parabolic unification | `README.md` |
| Remark 1.2 | `parabolic1.tex:1034` | Commentary on symbolic CAS vs. synthetic proof style | `README.md` |
| Problem 1.1 | `parabolic1.tex:1102` | Open research question (higher-dimensional generalizations) | `README.md` |
| Convention 2.1 | `parabolic1.tex:1121` | `Papers.arxiv_math_0512416.ephForm`, `Papers.arxiv_math_0512416.EPHClifford` | `CliffordAlgebra.lean` |
| Remark 2.1 | `parabolic1.tex:1180` | `Papers.arxiv_math_0512416.evenEllipticAlgEquiv`, `Papers.arxiv_math_0512416.evenParabolicAlgEquiv`, `Papers.arxiv_math_0512416.evenHyperbolicAlgEquiv`, `Papers.arxiv_math_0512416.evenHyperbolicNullAlgEquiv` | `CliffordAlgebra.lean` |
| Lemma 2.1 | `parabolic1.tex:1295` | `Papers.arxiv_math_0512416.moebiusAct_subgroupN`, `Papers.arxiv_math_0512416.moebiusAct_subgroupA`, `Papers.arxiv_math_0512416.hasDerivAt_moebiusAct_subgroupN`, `Papers.arxiv_math_0512416.hasDerivAt_moebiusAct_subgroupA` | `OrbitsAndCycles.lean` |
| Lemma 2.2 | `parabolic1.tex:1356` | `Papers.arxiv_math_0512416.kOrbit_eq_of_moebiusAct`, `Papers.arxiv_math_0512416.moebiusAct_subgroupK_orbit`, `Papers.arxiv_math_0512416.kOrbit_curvature_at_vertex` | `OrbitsAndCycles.lean` |
| Lemma 2.3 | `parabolic1.tex:1373` | `Papers.arxiv_math_0512416.kOrbit_elliptic_circle`, `Papers.arxiv_math_0512416.kOrbit_elliptic_circle_coaxal`, `Papers.arxiv_math_0512416.kOrbit_parabolic_focus_directrix`, `Papers.arxiv_math_0512416.kOrbit_hyperbolic_canonical`, `Papers.arxiv_math_0512416.kOrbit_hyperbolic_focus`, `Papers.arxiv_math_0512416.hasDerivAt_moebiusAct_subgroupK` | `OrbitsAndCycles.lean` |
| Lemma 2.4 | `parabolic1.tex:1434` | `Papers.arxiv_math_0512416.coneSection_kOrbit`, `Papers.arxiv_math_0512416.coneSection_kOrbit_neg`, `Papers.arxiv_math_0512416.coneGenerator_same_angle` | `OrbitsAndCycles.lean`, `CycleSpaceFSCc.lean` |
| Remark 2.2 | `parabolic1.tex:1452` | `Papers.arxiv_math_0512416.remark2_2_vectorFields_on_realAxis`, `Papers.arxiv_math_0512416.remark2_2_hyperbolic_min_focalLength`, `Papers.arxiv_math_0512416.remark2_2_hyperbolic_inv_symmetry`, `Papers.arxiv_math_0512416.errata_remark2_7_2_counterexample` | `CycleSpaceFSCc.lean` |
| Lemma 2.5 | `parabolic1.tex:1487` | `Papers.arxiv_math_0512416.fixSubgroupMat`, `Papers.arxiv_math_0512416.subgroupK_eq_fixSubgroupMat`, `Papers.arxiv_math_0512416.subgroupN'_eq_fixSubgroupMat`, `Papers.arxiv_math_0512416.subgroupA'_eq_fixSubgroupMat`, `Papers.arxiv_math_0512416.moebiusAct_fixE1_iff`, `Papers.arxiv_math_0512416.moebiusAct_fixSubgroupMat_orbit`, `Papers.arxiv_math_0512416.hasDerivAt_moebiusAct_fixSubgroup` | `OrbitsAndCycles.lean` |
| Remark 2.3 | `parabolic1.tex:1556` | `Papers.arxiv_math_0512416.fixSubgroupMat`, `Papers.arxiv_math_0512416.errata_remark2_9_1_counterexample`, `Papers.arxiv_math_0512416.subgroupA''Flip`, `Papers.arxiv_math_0512416.moebiusAct_hyperbolic_flip` | `OrbitsAndCycles.lean`, `CycleSpaceFSCc.lean` |
| Lemma 2.6 | `parabolic1.tex:1577` | `Papers.arxiv_math_0512416.sl2_factor_axb_fix`, `Papers.arxiv_math_0512416.mem_closure_axb_and_fix` | `OrbitsAndCycles.lean` |
| Definition 2.1 | `parabolic1.tex:1596` | `Papers.arxiv_math_0512416.CycleCoeffs`, `Papers.arxiv_math_0512416.cycleQuadric`, `Papers.arxiv_math_0512416.cycleQuadric_iff_clifford`, `Papers.arxiv_math_0512416.cycleQuadric_iff_compl` | `OrbitsAndCycles.lean` |
| Definition 2.2 | `parabolic1.tex:1648` | `Papers.arxiv_math_0512416.cycleCenter`, `Papers.arxiv_math_0512416.cycleCenter_eph_reflection_midpoint` | `CycleSpaceFSCc.lean` |
| Remark 2.4 | `parabolic1.tex:1657` | `Papers.arxiv_math_0512416.cycleQuadric`, `Papers.arxiv_math_0512416.cycleCenter`, `Papers.arxiv_math_0512416.fscMatrix` (independent signatures `σ, σ̊, σ̆`) | `OrbitsAndCycles.lean`, `CycleSpaceFSCc.lean` |
| Lemma 2.7 | `parabolic1.tex:1679` | `Papers.arxiv_math_0512416.transformCycleCoeffs`, `Papers.arxiv_math_0512416.cycleQuadric_transformCycleCoeffs`, `Papers.arxiv_math_0512416.moebiusAct_preserves_cycles` | `OrbitsAndCycles.lean` |
| Definition 3.1 | `parabolic1.tex:1750` | `Papers.arxiv_math_0512416.fscMatrix`, `Papers.arxiv_math_0512416.fscMatrix_injective` | `CycleSpaceFSCc.lean` |
| Remark 3.1 | `parabolic1.tex:1790` | `Papers.arxiv_math_0512416.fscMatrix_quadric_factorization` | `CycleSpaceFSCc.lean` |
| Proposition 3.1 | `parabolic1.tex:1831` | `Papers.arxiv_math_0512416.sl2ToClifford_conj_fscMatrix` | `CycleSpaceFSCc.lean` |
| Example 3.1 | `parabolic1.tex:1874` | `Papers.arxiv_math_0512416.realLineCycle`, `Papers.arxiv_math_0512416.sl2ToClifford_conj_realLineCycle`, `Papers.arxiv_math_0512416.kOrbitCycle`, `Papers.arxiv_math_0512416.sl2ToClifford_conj_kOrbitCycle_subgroupK` | `CycleSpaceFSCc.lean` |
| Remark 3.2 | `parabolic1.tex:1925` | `Papers.arxiv_math_0512416.projCycleAct_intertwines` | `CycleSpaceFSCc.lean` |
| Corollary 3.1 | `parabolic1.tex:1980` | `Papers.arxiv_math_0512416.projCycleAct_intertwines` | `CycleSpaceFSCc.lean` |
| Remark 3.3 | `parabolic1.tex:1987` | `Papers.arxiv_math_0512416.kirillovMatrix`, `Papers.arxiv_math_0512416.kirillovMatrix_intertwine_fscMatrix` | `CycleSpaceFSCc.lean` |
| Definition 3.2 | `parabolic1.tex:2017` | `Papers.arxiv_math_0512416.cycleInner`, `Papers.arxiv_math_0512416.cycleInnerRe`, `Papers.arxiv_math_0512416.cycleDet`, `Papers.arxiv_math_0512416.cycleInner_self` | `CycleSpaceFSCc.lean` |
| Definition 3.3 | `parabolic1.tex:2057` | `Papers.arxiv_math_0512416.IsKNormalized`, `Papers.arxiv_math_0512416.kNormalize`, `Papers.arxiv_math_0512416.IsDetNormalized` | `CycleSpaceFSCc.lean` |
| Definition 3.4 | `parabolic1.tex:2074` | `Papers.arxiv_math_0512416.cycleFocus`, `Papers.arxiv_math_0512416.cycleFocus_eq_neg_cycleDet`, `Papers.arxiv_math_0512416.focalLength` | `CycleSpaceFSCc.lean` |
| Remark 3.4 | `parabolic1.tex:2098` | `Papers.arxiv_math_0512416.cycleFocus_parabola_geometry` | `CycleSpaceFSCc.lean` |
| Definition 3.5 | `parabolic1.tex:2114` | `Papers.arxiv_math_0512416.zeroRadiusCycle`, `Papers.arxiv_math_0512416.fscMatrix_zeroRadiusCycle_factorization`, `Papers.arxiv_math_0512416.zeroRadiusCycle_implementations_geometry` | `CycleSpaceFSCc.lean` |
| Remark 3.5 | `parabolic1.tex:2169` | `Papers.arxiv_math_0512416.zeroRadiusCycle_implementations_geometry` | `CycleSpaceFSCc.lean` |
| Lemma 3.1 | `parabolic1.tex:2182` | `Papers.arxiv_math_0512416.transformCycleCoeffs_zeroRadiusCycle`, `Papers.arxiv_math_0512416.sl2ToClifford_conj_zeroRadiusCycle` | `CycleSpaceFSCc.lean` |
| Definition 3.6 | `parabolic1.tex:2195` | `Papers.arxiv_math_0512416.IsSelfAdjointCycle`, `Papers.arxiv_math_0512416.isSelfAdjointCycle_iff_n_eq_zero`, `Papers.arxiv_math_0512416.isSelfAdjointCycle_iff_cycleInnerRe`, `Papers.arxiv_math_0512416.def3_6_parabolic_trace_degeneracy` | `CycleSpaceFSCc.lean` |
| Lemma 3.2 | `parabolic1.tex:2212` | `Papers.arxiv_math_0512416.isSelfAdjointCycle_transformCycleCoeffs` | `CycleSpaceFSCc.lean` |
| Remark 3.6 | `parabolic1.tex:2222` | `Papers.arxiv_math_0512416.isSelfAdjointCycle_transformCycleCoeffs` | `CycleSpaceFSCc.lean` |
| Definition 4.1 | `parabolic1.tex:2283` | `Papers.arxiv_math_0512416.IsCycleOrthogonal`, `Papers.arxiv_math_0512416.isCycleOrthogonal_iff_add_cycleInner` | `CycleSpaceFSCc.lean` |
| Lemma 4.1 | `parabolic1.tex:2299` | `Papers.arxiv_math_0512416.isCycleOrthogonal_transformCycleCoeffs` | `CycleSpaceFSCc.lean` |
| Lemma 4.2 | `parabolic1.tex:2313` | `Papers.arxiv_math_0512416.isCycleOrthogonal_iff_coeffs`, `Papers.arxiv_math_0512416.isCycleOrthogonal_eph_specializations` | `CycleSpaceFSCc.lean` |
| Corollary 4.1 | `parabolic1.tex:2339` | `Papers.arxiv_math_0512416.isCycleOrthogonal_self_iff_cycleDet`, `Papers.arxiv_math_0512416.isCycleOrthogonal_self_iff_zeroRadiusCycle`, `Papers.arxiv_math_0512416.isCycleOrthogonal_forall_ne_zero_iff`, `Papers.arxiv_math_0512416.isCycleOrthogonal_double_perp_iff` | `OrthogonalityAndInversions.lean` |
| Lemma 4.3 | `parabolic1.tex:2357` | `Papers.arxiv_math_0512416.isCycleOrthogonal_zeroRadiusCycle_iff`, `Papers.arxiv_math_0512416.isCycleOrthogonal_zeroRadiusCycle_iff_center` | `OrthogonalityAndInversions.lean` |
| Proposition 4.1 | `parabolic1.tex:2372` | `Papers.arxiv_math_0512416.projCycle_intertwines_orthogonality_at`, `Papers.arxiv_math_0512416.projCycle_intertwines_orthogonality` | `OrthogonalityAndInversions.lean` |
| Corollary 4.2 | `parabolic1.tex:2403` | `Papers.arxiv_math_0512416.projCycle_map_ext_of_zeroRadiusCycle` | `OrthogonalityAndInversions.lean` |
| Remark 4.1 | `parabolic1.tex:2410` | `Papers.arxiv_math_0512416.cycleTangentAt` | `OrthogonalityAndInversions.lean` |
| Proposition 4.2 | `parabolic1.tex:2427` | `Papers.arxiv_math_0512416.ghostCycle`, `Papers.arxiv_math_0512416.ghostCycle_defining_properties`, `Papers.arxiv_math_0512416.ghostCycle_tangent_passes_center` | `OrthogonalityAndInversions.lean` |
| Remark 4.2 | `parabolic1.tex:2459` | `Papers.arxiv_math_0512416.ghostCycle_real_line_symmetry` | `OrthogonalityAndInversions.lean` |
| Lemma 4.4 | `parabolic1.tex:2503` | `Papers.arxiv_math_0512416.isCycleOrthogonal_cycleConjCoeffs_iff`, `Papers.arxiv_math_0512416.cycleConjCoeffs_zeroRadiusCycle`, `Papers.arxiv_math_0512416.cycleQuadric_cycleConjCoeffs_iff` | `OrthogonalityAndInversions.lean` |
| Definition 4.2 | `parabolic1.tex:2545` | `Papers.arxiv_math_0512416.cycleFracAct`, `Papers.arxiv_math_0512416.cycleConjCoeffs`, `Papers.arxiv_math_0512416.fscMatrix_conj_eq` | `OrthogonalityAndInversions.lean` |
| Remark 4.3 | `parabolic1.tex:2562` | `Papers.arxiv_math_0512416.cycleConjCoeffs_conj_self` | `OrthogonalityAndInversions.lean` |
| Proposition 4.3 | `parabolic1.tex:2582` | `Papers.arxiv_math_0512416.cycleQuadric_cycleFracAct_master_identity`, `Papers.arxiv_math_0512416.isCycleOrthogonal_inversion_invariance`, `Papers.arxiv_math_0512416.cycleFracAct_fixed_of_ghostCycle` | `OrthogonalityAndInversions.lean` |
| Proposition 4.4 | `parabolic1.tex:2609` | `Papers.arxiv_math_0512416.reflection_eq_cycleConjCoeffs_of_realLine` | `OrthogonalityAndInversions.lean` |
| Lemma 4.5 | `parabolic1.tex:2626` | `Papers.arxiv_math_0512416.realLineConjCycle`, `Papers.arxiv_math_0512416.realLineConjCycle_properties` | `OrthogonalityAndInversions.lean` |
| Proposition 4.5 | `parabolic1.tex:2661` | `Papers.arxiv_math_0512416.yaglomInversion2nd`, `Papers.arxiv_math_0512416.yaglomInversion2nd_eq_comp_three` | `OrthogonalityAndInversions.lean` |
| Remark 4.4 | `parabolic1.tex:2670` | `Papers.arxiv_math_0512416.yaglomInversion2nd_eq_comp_three` | `OrthogonalityAndInversions.lean` |
| Definition 4.3 | `parabolic1.tex:2721` | `Papers.arxiv_math_0512416.IsFocalOrthogonal`, `Papers.arxiv_math_0512416.isFocalOrthogonal_iff_trace` | `FocalOrthogonality.lean` |
| Remark 4.5 | `parabolic1.tex:2736` | `Papers.arxiv_math_0512416.IsFocalOrthogonal` | `FocalOrthogonality.lean` |
| Remark 4.6 | `parabolic1.tex:2760` | `Papers.arxiv_math_0512416.isFocalOrthogonal_not_symm`, `Papers.arxiv_math_0512416.isFocalOrthogonal_transformCycleCoeffs` | `FocalOrthogonality.lean` |
| Lemma 4.6 | `parabolic1.tex:2776` | `Papers.arxiv_math_0512416.cycleConjCoeffs_realLineCycle_and_focal_invariance`, `Papers.arxiv_math_0512416.cycleFracAct_and_conj_factorization_of_s1_n_eq_zero` | `FocalOrthogonality.lean` |
| Proposition 4.6 | `parabolic1.tex:2796` | `Papers.arxiv_math_0512416.isFocalOrthogonal_iff_poly_and_invariants` | `FocalOrthogonality.lean` |
| Proposition 4.7 | `parabolic1.tex:2814` | `Papers.arxiv_math_0512416.fGhostCycle`, `Papers.arxiv_math_0512416.fGhostCycle_properties` | `FocalOrthogonality.lean` |
| Definition 5.1 | `parabolic1.tex:2862` | `Papers.arxiv_math_0512416.cycleRadiusSq`, `Papers.arxiv_math_0512416.cycleDiameterSq` | `MetricsConformality.lean` |
| Lemma 5.1 | `parabolic1.tex:2873` | `Papers.arxiv_math_0512416.cycleRadiusSq_of_isDetNormalized` | `MetricsConformality.lean` |
| Remark 5.1 | `parabolic1.tex:2889` | `Papers.arxiv_math_0512416.cycleRadiusSq_eq_neg_four_focalLength_mul_focus_snd` | `MetricsConformality.lean` |
| Definition 5.2 | `parabolic1.tex:2915` | `Papers.arxiv_math_0512416.ephDistSq`, `Papers.arxiv_math_0512416.parabolicDistSq` | `MetricsConformality.lean` |
| Definition 5.3 | `parabolic1.tex:2925` | `Papers.arxiv_math_0512416.lengthFromCenterSq`, `Papers.arxiv_math_0512416.lengthFromFocusSq` | `MetricsConformality.lean` |
| Remark 5.2 | `parabolic1.tex:2934` | `Papers.arxiv_math_0512416.lengthFromCenterSq_properties` | `MetricsConformality.lean` |
| Lemma 5.2 | `parabolic1.tex:2950` | `Papers.arxiv_math_0512416.variational_ephDistSq`, `Papers.arxiv_math_0512416.variational_ephDistSq_horizontal`, `Papers.arxiv_math_0512416.variational_parabolicDistSq`, `Papers.arxiv_math_0512416.ephDistSq_of_mul_eq_one` | `MetricsConformality.lean` |
| Corollary 5.1 | `parabolic1.tex:3005` | `Papers.arxiv_math_0512416.cycleInnerRe_eq_center_dist_sub_radii`, `Papers.arxiv_math_0512416.errata_cor5_1_counterexample` | `MetricsConformality.lean` |
| Remark 5.3 | `parabolic1.tex:3029` | `Papers.arxiv_math_0512416.ephDistSq_zero_sub_parabolicDistSq` | `MetricsConformality.lean` |
| Lemma 5.3 | `parabolic1.tex:3044` | `Papers.arxiv_math_0512416.cycleFromCenter_characterization`, `Papers.arxiv_math_0512416.cycleFromFocus_characterization`, `Papers.arxiv_math_0512416.focalParam_satisfies_quadratic` | `MetricsConformality.lean` |
| Remark 5.4 | `parabolic1.tex:3085` | `Papers.arxiv_math_0512416.parabolicDistSq_eq_focalParam`, `Papers.arxiv_math_0512416.errata_rem5_11_3_counterexample` | `MetricsConformality.lean` |
| Definition 5.4 | `parabolic1.tex:3126` | `Papers.arxiv_math_0512416.IsConformalSqAt`, `Papers.arxiv_math_0512416.IsSL2ConformalSq` | `MetricsConformality.lean` |
| Proposition 5.1 | `parabolic1.tex:3140` | `Papers.arxiv_math_0512416.isSL2ConformalSq_ephDistSq_iff`, `Papers.arxiv_math_0512416.isSL2ConformalSq_parabolicDistSq_iff`, `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromCenterSq_iff`, `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromCenterSq_of_eph_nonzero`, `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromFocusSq_iff`, `Papers.arxiv_math_0512416.no_real_focalCycle_of_mul_eq_one`, `Papers.arxiv_math_0512416.not_isSL2RealFocalConformal_of_mul_eq_one`, `Papers.arxiv_math_0512416.isSL2RealFocalConformal_iff`, `Papers.arxiv_math_0512416.isSL2ComplexFocalConformal_of_mul_eq_one`, `Papers.arxiv_math_0512416.focalParam_radicand_neg_of_mul_eq_one` | `MetricsConformality.lean`, `ArcLengthPerpendicularity.lean` |
| Proposition 5.2 | `parabolic1.tex:3191` | `Papers.arxiv_math_0512416.parabolicFocalConformality_vertical` | `ArcLengthPerpendicularity.lean` |
| Remark 5.5 | `parabolic1.tex:3217` | `Papers.arxiv_math_0512416.remark5_5_parabolic_unit_cycles`, `Papers.arxiv_math_0512416.lengthFromCenterSq_properties`, `Papers.arxiv_math_0512416.parabolicDistSq` | `ArcLengthPerpendicularity.lean`, `MetricsConformality.lean` |
| Lemma 5.4 | `parabolic1.tex:3238` | `Papers.arxiv_math_0512416.ephLineElement`, `Papers.arxiv_math_0512416.arcLengthEPH`, `Papers.arxiv_math_0512416.arcLengthEPH_moebiusAct` | `ArcLengthPerpendicularity.lean` |
| Lemma 5.5 | `parabolic1.tex:3278` | `Papers.arxiv_math_0512416.parabolaArc`, `Papers.arxiv_math_0512416.arcLengthEPH_parabolaArc_moebiusAct` | `ArcLengthPerpendicularity.lean` |
| Definition 5.5 | `parabolic1.tex:3294` | `Papers.arxiv_math_0512416.IsLocalExtrPerp`, `Papers.arxiv_math_0512416.IsPerpendicular`, `Papers.arxiv_math_0512416.IsLocalExtrPerp.isPerpendicular` | `Perpendicularity.lean` |
| Remark 5.6 | `parabolic1.tex:3302` | `Papers.arxiv_math_0512416.perpendicular_not_symm_and_not_scale_left` | `Perpendicularity.lean` |
| Lemma 5.6 | `parabolic1.tex:3318` | `Papers.arxiv_math_0512416.isPerpendicular_lengthFromCenterSq_and_orthogonal`, `Papers.arxiv_math_0512416.isPerpendicular_lengthFromFocusSq_and_focalOrthogonal` | `Perpendicularity.lean` |
| Lemma 5.7 | `parabolic1.tex:3343` | `Papers.arxiv_math_0512416.isPerpendicular_ephDistSq_iff`, `Papers.arxiv_math_0512416.isPerpendicular_parabolicDistSq_iff`, `Papers.arxiv_math_0512416.isPerpendicular_lengthFromCenterSq_explicit`, `Papers.arxiv_math_0512416.isPerpendicular_lengthFromFocusSq_explicit` | `Perpendicularity.lean` |
| Lemma 5.8 | `parabolic1.tex:3382` | `Papers.arxiv_math_0512416.isPerpendicular_elliptic_same_sig`, `Papers.arxiv_math_0512416.isPerpendicular_parabolic_focus`, `Papers.arxiv_math_0512416.isPerpendicular_hyperbolic_same_sig` | `Perpendicularity.lean` |
| Remark 5.7 | `parabolic1.tex:3407` | `Papers.arxiv_math_0512416.isPerpendicular_parabolicDistSq_iff`, `Papers.arxiv_math_0512416.parabolicDistSq` | `Perpendicularity.lean`, `MetricsConformality.lean` |
| Definition 6.1 | `parabolic1.tex:3437` | `Papers.arxiv_math_0512416.IsInfinitesimalRadiusCycle` | `InfinitesimalCycles.lean` |
| Lemma 6.1 | `parabolic1.tex:3442` | `Papers.arxiv_math_0512416.infCycleN`, `Papers.arxiv_math_0512416.infCycle`, `Papers.arxiv_math_0512416.infCycle_properties`, `Papers.arxiv_math_0512416.infCycle_other_root_not_infinitesimal` | `InfinitesimalCycles.lean` |
| Lemma 6.2 | `parabolic1.tex:3484` | `Papers.arxiv_math_0512416.infCycle_parabolic_points`, `Papers.arxiv_math_0512416.below_focus_parabolic_dist_vs_focal_length` | `InfinitesimalCycles.lean` |
| Lemma 6.3 | `parabolic1.tex:3517` | `Papers.arxiv_math_0512416.infCycle_sl2_invariance`, `Papers.arxiv_math_0512416.cycleConjCoeffs_infinitesimal_invariance` | `InfinitesimalCycles.lean` |
| Lemma 6.4 | `parabolic1.tex:3543` | `Papers.arxiv_math_0512416.infCycle_orthogonality_and_fOrthogonality` | `InfinitesimalCycles.lean` |
| Definition 6.2 | `parabolic1.tex:3581` | `Papers.arxiv_math_0512416.IsInfinitesimallyConformalFocusAt`, `Papers.arxiv_math_0512416.IsSL2InfinitesimallyConformalFocus` | `InfinitesimalCycles.lean` |
| Remark 6.1 | `parabolic1.tex:3592` | `Papers.arxiv_math_0512416.IsInfinitesimallyConformalFocusAt` | `InfinitesimalCycles.lean` |
| Proposition 6.1 | `parabolic1.tex:3609` | `Papers.arxiv_math_0512416.infinitesimal_conformal_focus_parabolic`, `Papers.arxiv_math_0512416.isSL2InfinitesimallyConformalFocus_iff`, `Papers.arxiv_math_0512416.infCycle_focal_conformal_factor_limit` | `InfinitesimalCycles.lean` |
| Remark 6.2 | `parabolic1.tex:3648` | `Papers.arxiv_math_0512416.hyperreal_dualNumber_mul_approx` | `InfinitesimalCycles.lean` |
| Definition 7.1 | `parabolic1.tex:3689` | `Papers.arxiv_math_0512416.zeroRadiusCycleInf`, `Papers.arxiv_math_0512416.projZeroRadiusCycleInf` | `GlobalCayley.lean` |
| Lemma 7.1 | `parabolic1.tex:3696` | `Papers.arxiv_math_0512416.unitCycle_conj_zeroRadiusCycle_origin`, `Papers.arxiv_math_0512416.zeroRadiusCycle_origin_tfae`, `Papers.arxiv_math_0512416.stereographic_quadric_correspondence` | `GlobalCayley.lean` |
| Lemma 7.2 | `parabolic1.tex:3772` | `Papers.arxiv_math_0512416.moebiusAct_elliptic_upperHalfPlane`, `Papers.arxiv_math_0512416.moebiusAct_parabolic_upperHalfPlane`, `Papers.arxiv_math_0512416.moebiusAct_hyperbolic_upperHalfPlane_to_any` | `GlobalCayley.lean` |
| Remark 7.1 | `parabolic1.tex:3910` | `Papers.arxiv_math_0512416.HypDoubleCover`, `Papers.arxiv_math_0512416.hypDoubleCover_kOrbit_and_realAxes` | `GlobalCayley.lean` |
| Lemma 8.1 | `parabolic1.tex:4130` | `Papers.arxiv_math_0512416.cayley_elliptic_unitDisk_and_transitivity`, `Papers.arxiv_math_0512416.cayley_hyperbolic_unitCircle_and_transitivity`, `Papers.arxiv_math_0512416.mem_hypConformalDisk_hypCayleyConjAct_iff` | `GlobalCayley.lean` |
| Lemma 8.2 | `parabolic1.tex:4285` | `Papers.arxiv_math_0512416.parabCayley_unitDisk_eCenter`, `Papers.arxiv_math_0512416.parabCayley_unitDisk_hFocus`, `Papers.arxiv_math_0512416.parabCayley_unitDisk_pFocus` | `GlobalCayley.lean` |
| Remark 8.1 | `parabolic1.tex:4346` | `Papers.arxiv_math_0512416.unitCircle_uniform_lengthFromCenterSq` | `GlobalCayley.lean` |
| Lemma 8.3 | `parabolic1.tex:4363` | `Papers.arxiv_math_0512416.parabCayley_nOrbits_concentric` | `GlobalCayley.lean` |
| Lemma 8.4 | `parabolic1.tex:4377` | `Papers.arxiv_math_0512416.parabCayley_nPrimeOrbits_pFocus_equidistant` | `GlobalCayley.lean` |
| Remark 8.2 | `parabolic1.tex:4391` | `Papers.arxiv_math_0512416.cayleyCandidate_mul_conj` | `GlobalCayley.lean` |
| Lemma 8.5 | `parabolic1.tex:4411` | `Papers.arxiv_math_0512416.cayleyCycle`, `Papers.arxiv_math_0512416.cayleyCycle_properties`, `Papers.arxiv_math_0512416.parabCayleyCycle`, `Papers.arxiv_math_0512416.parabCayleyCycle_properties` | `ParabolicCayleyInfinitesimal.lean` |
| Corollary 8.1 | `parabolic1.tex:4460` | `Papers.arxiv_math_0512416.parabCayley_aOrbits_properties`, `Papers.arxiv_math_0512416.parabCayley_kOrbits_focalLength` | `ParabolicCayleyInfinitesimal.lean` |
| Lemma 8.6 | `parabolic1.tex:4486` | `Papers.arxiv_math_0512416.infCycle_parabCayleyCycle_properties`, `Papers.arxiv_math_0512416.infCycle_parabCayleyCycle_fOrthogonal_iff`, `Papers.arxiv_math_0512416.parabCayleyCycle_generic_not_preserve_fOrthogonal` | `ParabolicCayleyInfinitesimal.lean` |

## Formalization Notes

This section records statement discrepancies found while formalizing Vladimir V. Kisil, *Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416v11`; SIGMA 6 (2010), 076; `parabolic1.tex`) in Lean 4 under standard Lean axioms. For each entry, we cite the compiled location in `parabolic1.tex`, summarize the printed formula or condition vs. the repaired statement proved in `Papers/arxiv_math_0512416/`, and identify the compiling Lean counterexample satisfying the paper's standing assumptions.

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

*(Note on Definition 3.6, `parabolic1.tex:2195–2203`: Definition 3.6 explicitly restricts the trace characterization `Re ⟨C^s_{σ̆}, R^s_{σ̆}⟩ = 0` to `σ_c ≠ 0` and defines self-adjoint cycles in all signatures by `n = 0`. Both statements hold unconditionally in Lean (`isSelfAdjointCycle_iff_n_eq_zero`, `isSelfAdjointCycle_iff_cycleInnerRe`), while `def3_6_parabolic_trace_degeneracy` neutrally illustrates why Definition 3.6 restricts the trace characterization to `σ_c ≠ 0`.)*

---

### Section 4: Orthogonality, Inversions, and Focal Orthogonality (`OrthogonalityAndInversions.lean`, `FocalOrthogonality.lean`)

6. **Lemma 4.3 (`parabolic1.tex`, §4.1) — Zero-radius orthogonality equation and signature hypothesis**
   - **Printed statement**: A cycle `(k, l, n, m)` is `σ_c`-orthogonal to `Z(u, v)` if `k(u² k - σ v²) - 2(l u + n σ_c v) + m = 0`, i.e., its `σ`-implementation passes through `(u, σ_c v)` (which `parabolic1.tex:2367` calls the `σ_c`-centre of `Z^σ(u, v)`).
   - **Discrepancy and repair**: The printed orthogonality equation contains an extra factor `k` on `u²` (`u² k`) and a reversed sign on `2 σ_c n v` (`-2 σ_c n v` in place of `+2 σ_c n v`; e.g., when `σ = -1, σ_c = -1` at `c = ⟨2, 0, 1, -2⟩, p = (1, 1)`). Correspondingly, by Definition 2.2 (`cycleCenter`), the `σ_c`-centre of `Z^σ(u, v)` is `(u, -σ_c v)` rather than `(u, σ_c v)`, and incidence of `c` at `(u, -σ_c v)` coincides with `σ_c`-orthogonality to `Z^σ(u, v)` iff `σ * σ_c² = σ` (at `σ = 1, σ_c = 0`, `c = ⟨1, 0, 0, 0⟩` passes through `(0, 0)` while failing `0`-orthogonality to `Z¹(0, 1)`).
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

11. **Definition 4.3 (`parabolic1.tex`, §4.3) — Focal-orthogonality trace formula degeneracy at `σ_c = 0`**
    - **Printed statement**: A cycle `C` is f-orthogonal to `C̃` (`C ⊥_f C̃`) if `Re tr(C^{s₁}_{σ_c} C̃^s_{σ_c} C^{s₁}_{σ_c} R^s_{σ_c}) = 0`, meaning that `C^{s₁}_{σ_c} C̃^s_{σ_c} C^{s₁}_{σ_c}` is self-adjoint.
    - **Discrepancy and repair**: Defining `IsFocalOrthogonal σ_c s₁ s c c_tilde := IsSelfAdjointCycle (cycleConjCoeffs σ_c s₁ s c c_tilde)` agrees with the trace formula whenever `σ_c ≠ 0` and `s² = 1` over a field of characteristic `≠ 2` (`isFocalOrthogonal_iff_trace`), whereas at `σ_c = 0` the literal trace vanishes identically (`cycleInnerRe_realLineCycle_zero_left`). At `σ_c = 0, s₁ = 1, s = 1`, `c = ⟨1, 0, 1, -1⟩` and `c̃ = ⟨0, 0, 1, 0⟩` yield trace `0` while `(cycleConjCoeffs 0 1 1 c c̃).n = -1 ≠ 0` (`¬ IsFocalOrthogonal 0 1 1 c c̃`).
    - **Lean witness & repair**: `errata_def4_3_trace_parabolic_counterexample`; repaired in `IsFocalOrthogonal` and `isFocalOrthogonal_iff_trace` (`FocalOrthogonality.lean`).

12. **Lemma 4.6(1) (`parabolic1.tex`, §4.3) — `(2, 1)`-entry sign and `SL(2, ℝ)` determinant condition for self-adjoint cycle inversion**
    - **Printed statement**: When `s * det(C_{s₁}) ≠ 0` and `s₁ n = 0`, inversion in `c = (k, l, n, m)` equals the composition of `SL(2, ℝ)`-action by `[[l, -m e₀], [k e₀, -l]]` and reflection in the real line.
    - **Discrepancy and repair**: Under `sl2ToClifford` (`[[a, b e₀], [-c e₀, d]]`), the printed matrix `[[l, -m e₀], [k e₀, -l]]` corresponds to the scalar matrix `[[l, -m], [-k, -l]]` of determinant `-(l² + m k)`, which vanishes at `c₁ = ⟨1, 1, 0, -1⟩` despite `cycleDet (-1) 1 c₁ = 2 ≠ 0`, and at `c₂ = ⟨1, 1, 0, 0⟩, p = (2, 0)` has determinant `-1 ≠ 1` and maps `(2, 0)` to `(-2/3, 0)` instead of `cycleFracAct (-1) 1 c₂ (2, 0) = (2, 0)`. Replacing `+k e₀` with `-k e₀` yields `cycleRepGL2 c = [[l, -m], [k, -l]]` of determinant `m k - l² = -cycleDet σ_c 1 c`; this factors every `s₁ n = 0` inversion as real-axis reflection followed by a `GL(2)` Möbius map, and normalizes into `SL(2, ℝ)` specifically when `0 < m k - l²` (for `c₃ = ⟨1, 0, 0, -1⟩`, `(cycleRepGL2 c₃).det = -1 < 0`, so no real scalar multiple lies in `SL(2, ℝ)`).
    - **Lean witness & repair**: `errata_lemma4_22_1_counterexample`; repaired in `cycleFracAct_and_conj_factorization_of_s1_n_eq_zero` (`FocalOrthogonality.lean`).

13. **Lemma 4.6(2) (`parabolic1.tex:2780`, §4.3) — Omitted `s₁²` factor in real-line image and invariance of focal orthogonality at `σ_c = 0`**
    - **Printed statement**: The image `C^{s₁}_{σ_c} R^s_{σ_c} C^{s₁}_{σ_c}` is `(2 s s₁ σ_c k n, 2 s s₁ σ_c l n, s² (l² + σ_c n² - m k), 2 s s₁ σ_c m n)`, and whenever `s * det(C_{s₁}) ≠ 0` and either `s₁ n = 0` (self-adjoint `c`) or `σ_c = 0` (parabolic cycle space), conjugation by `C` maps `R` to a nonzero scalar multiple of `R` and preserves focal orthogonality.
    - **Discrepancy and repair**: (i) The third coordinate of `C^{s₁}_{σ_c} R^s_{σ_c} C^{s₁}_{σ_c}` omits `s₁²` on `σ_c n²`, which is genuinely needed since `s₁ = 0` is included in Definition 3.1 (`parabolic1.tex:1786–1788`) and Lemma 4.6(1) (`s₁ n = 0`): the true coordinate is `s² (l² + σ_c s₁² n² - m k)` (at `σ_c = 1, s₁ = 0, s = 1, c = ⟨1, 1, 1, 0⟩`, `cycleDet 1 0 c = 1 ≠ 0` and true `n' = 1`, whereas the printed formula evaluates to `2`). (ii) Although `cycleConjCoeffs σ_c s₁ s c (realLineCycle R)` is a nonzero scalar multiple of `realLineCycle R` under `s₁ * c.n = 0 ∨ σ_c = 0`, conjugation preserves `IsFocalOrthogonal σ_c s s` in general under the self-adjoint hypothesis `s₁ * c.n = 0` (covering all `σ_c`, including `σ_c = 0`), whereas at `σ_c = 0` with `s₁ * c.n ≠ 0` invariance fails in general: for `c = ⟨1, 0, 1, -1⟩` (`cycleDet 0 1 c = 1 ≠ 0`), `cycleConjCoeffs 0 1 1 c (realLineCycle ℝ) = realLineCycle ℝ`, yet `IsFocalOrthogonal 0 1 1 ⟨0, 1, 0, 0⟩ ⟨1, 0, 0, 0⟩` holds while `IsFocalOrthogonal 0 1 1 (cycleConjCoeffs 0 1 1 c ⟨0, 1, 0, 0⟩) (cycleConjCoeffs 0 1 1 c ⟨1, 0, 0, 0⟩)` fails.
    - **Lean witness & repair**: `errata_lemma4_22_s1_sq_counterexample` and `errata_lemma4_22_2_counterexample`; repaired in `cycleConjCoeffs_realLineCycle_and_focal_invariance` (`FocalOrthogonality.lean`).

14. **Proposition 4.6 (`parabolic1.tex`, §4.3) — Sign of `e₁² n²` and inner-product parameter in focal orthogonality**
    - **Printed statement**: Focal orthogonality of `C_p^s` to `C̃_p^s` is given by `ñ(l² - e₁² n² - m k) + m̃ n k - 2 l̃ n l + k̃ m n = 0` or `ñ det(C_{σ_c}^s) + n ⟨C_p^s, C̃_p^s⟩ = 0`.
    - **Discrepancy and repair**: Over any commutative ring `R`, for every `σ_c : R` and `s² = 1`, the `(2, 1)`-conjugation entry gives `ñ(l² + σ_c n² - m k) + m̃ n k - 2 l̃ n l + k̃ m n = 0`, equivalently `ñ det(C_{σ_c}^1) + n ⟨C_{σ_c}^1, C̃_{σ_c}^1⟩ = 0` (with `+σ_c n²` and `cycleInnerRe σ_c` in place of the parabolic inner product). At `σ_c = 1, s = 1`, `c = ⟨1, 0, 1, 0⟩`, `c̃ = ⟨0, 0, 1, -1⟩`, `IsFocalOrthogonal 1 1 1 c c̃` holds while both printed expressions evaluate to `-2`.
    - **Lean witness & repair**: `errata_prop4_23_counterexample`; repaired in `isFocalOrthogonal_iff_poly_and_invariants` (`FocalOrthogonality.lean`).

15. **Proposition 4.7(2) (`parabolic1.tex`, §4.3) — Sign of focus parameter for the f-ghost cycle**
    - **Printed statement**: The `χ(σ)`-centre of the f-ghost cycle `C^{χ(σ)}_{σ_c} R^{σ_c}_{σ_c} C^{χ(σ)}_{σ_c}` coincides with the `σ_c`-focus of `c`.
    - **Discrepancy and repair**: Direct evaluation gives `(l/k, (l² - σ_c n² - m k)/(2 n k)) = cycleFocus (-σ_c) c`, i.e. the `(-σ_c)`-focus of `c`. At `σ = -1, σ_c = -1`, `c = ⟨1, 0, 1, 0⟩`, `cycleCenter 1 (fGhostCycle (-1) (-1) c) = (0, 1/2) = cycleFocus 1 c ≠ (0, -1/2) = cycleFocus (-1) c`, and the f-orthogonal line `L = ⟨0, 0, 1, 1⟩` passes through `(0, 1/2)` rather than `(0, -1/2)`.
    - **Lean witness & repair**: `errata_prop4_24_counterexample`; repaired in `fGhostCycle_properties` (`FocalOrthogonality.lean`).

---

### Section 5: Metric Properties, Conformality, and Perpendicularity (`MetricsConformality.lean`, `ArcLengthPerpendicularity.lean`, `Perpendicularity.lean`)

16. **Corollary 5.1 (`parabolic1.tex:3010`, §5.1) — Scalar part `Re` and `s² = 1` in the centre-radius inner product**
    - **Printed statement**: For `k`-normalized cycles (`k = k̃ = 1`), the Clifford inner product satisfies `⟨C^s_{σ̆}, C̃^s_{σ̆}⟩ = |c - c̃|_{σ̆}² - r_{σ̆}² - r̃_{σ̆}²`.
    - **Discrepancy and repair**: By Definition 3.2, `cycleInner σ_c s c c'` contains the `e₀₁`-bivector term `2 s (l ñ - n l̃) e₀₁` whenever `l ñ ≠ n l̃` (at `σ_c = -1, s = 1, c = ⟨1, 1, 0, 0⟩, c' = ⟨1, 0, 1, 0⟩`, its `e₀₁`-coefficient is `2 ≠ 0`), so the identity holds only for the scalar part `Re ⟨C^s_{σ̆}, C̃^s_{σ̆}⟩` (`cycleInnerRe`). Moreover, even for `cycleInnerRe`, the identity requires `s² = 1` (at `σ_c = 1, s = 0, c = ⟨1, 0, 1, 0⟩, c' = ⟨1, 0, 0, 0⟩`, `cycleInnerRe = 0 ≠ -1`).
    - **Lean witness & repair**: `errata_cor5_1_counterexample`; repaired in `cycleInnerRe_eq_center_dist_sub_radii` (`MetricsConformality.lean`).

17. **Proof of Lemma 5.3 (`parabolic1.tex`, §5.1) — Extraneous `σ_r` factor in `m`**
    - **Printed statement**: The parabola with `σ_r`-focus `(u, v)` passing through `(u', v')` has `m = 2 σ_r p v' - u'² + 2 u u' + σ v'²`.
    - **Discrepancy and repair**: Matching `cycleFocus σ_r ⟨1, u, p, m⟩ = (u, v)` and incidence at `(u', v')` gives `m = 2 p v' - u'² + 2 u u' + σ v'²` (without the extra `σ_r` factor on `2 p v'`). At `σ = 1, σ_r = -1`, `y = (0, 1)`, `y' = (2, 3)`, `p = 5`, the printed `m` fails incidence at `(2, 3)`.
    - **Lean witness & repair**: `errata_lemma5_10_proof_m_counterexample`; repaired in `cycleFromFocus_characterization` (`MetricsConformality.lean`).

18. **Remark 5.4(3) (`parabolic1.tex`, §5.1) — Sign of `(v - v')` in parabolic distance**
    - **Printed statement**: The parabolic distance satisfies `d²(y, y') = p² + 2(v - v')p`.
    - **Discrepancy and repair**: Since `p² + 2(v' - v)p = (u' - u)²`, the linear term is `+2(v' - v)p`. At `y = (0, 1), y' = (2, 2)`, `parabolicDistSq y y' = 4` whereas `p² + 2(1 - 2)p ≠ 4` for both signs of `p = ±√5 - 1`.
    - **Lean witness & repair**: `errata_rem5_11_3_counterexample`; repaired in `parabolicDistSq_eq_focalParam` (`MetricsConformality.lean`).

19. **Proposition 5.1(2) (`parabolic1.tex:3149–3152`, §5.2) — Omitted `σ_r ≠ 0` domain restriction from Remark 5.2(2)**
    - **Printed statement**: Lengths from centres (Eq. (5.5)) are `SL(2, R)`-conformal *"for any combination of values of `σ`, `σ̆` and `σ̊`"*, despite Remark 5.2(2) (`parabolic1.tex:2944–2947`) explicitly stating that *"the parabolic centre is not so useful. Correspondingly `(σ, 0)`-length from parabolic centre is not properly defined."*
    - **Discrepancy and repair**: Across all 18 EPH combinations `(σ, σ_r, σ_c) ∈ {-1, 0, 1} × {-1, 1} × {-1, 0, 1}` where `(σ, σ_r)`-centre length is properly defined (`σ_r ≠ 0`, per Remark 5.2(2)), `2 * σ_r - σ - σ_c ≠ 0 ∨ (σ_r = σ ∧ σ_c = σ)` holds automatically, so `IsSL2ConformalSq σ (lengthFromCenterSq σ σ_r σ_c)` holds unconditionally (`isSL2ConformalSq_lengthFromCenterSq_of_eph_nonzero`). The only literal discrepancy in Proposition 5.1(2) is failing to repeat Remark 5.2(2)'s `σ_r ≠ 0` domain restriction when stating Eq. (5.5) for *"any combination of values of `σ`, `σ̆` and `σ̊`"*: when Eq. (5.5) is evaluated at the excluded parabolic-centre value `σ_r = 0` with `2 * σ_r - σ - σ_c = 0` — specifically `(-1, 0, 1)` and `(1, 0, -1)` — `lengthFromCenterSq` reduces to `2 (σ_r - σ) v (v' - v)` and fails `SL(2, ℝ)`-conformality. In general over `ℝ`, `isSL2ConformalSq_lengthFromCenterSq_iff` proves `IsSL2ConformalSq σ (lengthFromCenterSq σ σ_r σ_c) ↔ 2 * σ_r - σ - σ_c ≠ 0 ∨ (σ_r = σ ∧ σ_c = σ)`.
    - **Lean witness & repair**: `isSL2ConformalSq_lengthFromCenterSq_of_eph_nonzero` and `errata_prop5_13_2_counterexample`; repaired in `isSL2ConformalSq_lengthFromCenterSq_iff` (`MetricsConformality.lean`).

20. **Proposition 5.1(3) (`parabolic1.tex`, §5.2) — Conformality of `l_{f_{σ_c}}` for all `σ_r ≠ 0`**
    - **Printed statement**: Lengths from foci are `SL(2, R)`-conformal for `σ_r ≠ 0` and any combination of `σ` and `σ_c`.
    - **Discrepancy and repair**: Across `σ ∈ {-1, 0, 1}`, `σ_r² = 1`, and `sign² = 1`, real-domain focal conformality `IsSL2RealFocalConformal` (requiring existence of a real focal cycle `0 ≤ focalRad` near `t = 0`) holds iff `σ * σ_r = -1 ∧ (σ_c ≠ 3 * σ_r ∨ sign = 1)`: (i) when `σ * σ_r = 1`, the focal radicand `focalRad σ σ_r y y' = σ_r(u' - u)² + (v' - v)² - σ σ_r v'²` converges to `-v² < 0` as `y' → y` (`focalParam_radicand_neg_of_mul_eq_one`, `no_real_focalCycle_of_mul_eq_one`), so no real focal cycle exists near `y` (`not_isSL2RealFocalConformal_of_mul_eq_one`), whereas extending `focalParam` to `ℂ` via `complexSqrt` restores genuine `SL(2, ℝ)`-conformality with positive conformal factor `1 / D(g, y)² > 0` for every `σ_c ∈ ℝ` (`isSL2ComplexFocalConformal_of_mul_eq_one`), matching the paper's symbolic GiNaC computation; (ii) when `σ = 0` (`not_isSL2ConformalSq_lengthFromFocusSq_parabolic`), for `σ_r = 1` the directional ratio under `g = subgroupN' (-1)` at `y = (0, 1)` along `(1, 0)` has unequal one-sided limits (`2 + √5` as `t → 0⁺` vs. `√5 - 2` as `t → 0⁻` at `(σ_c, sign) = (-1, 1)`), while for `σ_r = -1` the ratio along `(1, 1)` tends to `-1 < 0`; and (iii) when `σ * σ_r = -1`, `σ_c = 3 * σ_r`, and `sign = -1`, the leading constant term vanishes and the ratio tends to `0` (`not_isSL2ConformalSq_lengthFromFocusSq_exceptional`). In `MetricsConformality.lean`, `isSL2ConformalSq_lengthFromFocusSq_iff` is restricted to the real-domain regime `σ * σ_r ≠ 1` (covering `σ = 0` and `σ * σ_r = -1`, where all witness directions satisfy `0 ≤ focalRad`), while `isSL2RealFocalConformal_iff` in `ArcLengthPerpendicularity.lean` gives the full real-domain characterization across all `σ ∈ {-1, 0, 1}`.
    - **Lean witness & repair**: `errata_prop5_13_3_counterexample`, `focalParam_radicand_neg_of_mul_eq_one`, `no_real_focalCycle_of_mul_eq_one`, `not_isSL2RealFocalConformal_of_mul_eq_one`, `isSL2RealFocalConformal_iff`, and `isSL2ComplexFocalConformal_of_mul_eq_one` (`ArcLengthPerpendicularity.lean`); `not_isSL2ConformalSq_lengthFromFocusSq_parabolic`, `not_isSL2ConformalSq_lengthFromFocusSq_exceptional`, `isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_neg_one`, and `isSL2ConformalSq_lengthFromFocusSq_iff` (`MetricsConformality.lean`).

21. **Lemma 5.6 (`parabolic1.tex`, §5.3) — Signature sign and argument order in focal orthogonality**
    - **Printed statement**: If `AB` is `l_{f_s}`-perpendicular to `CD`, then the flat line cycle `AB` is `s`-focally orthogonal to the cycle `c` with focus at `A` passing through `B` (`flatLineCycle A B ⊥_f c` with signature `s`).
    - **Discrepancy and repair**: For `σ_r² = 1` and `c = cycleFromFocus σ A B p` (`p = focalParam σ σ_r sign A B`), local-extremum perpendicularity and tangency at `B` correspond to `IsFocalOrthogonal (-σ_r) 1 1 c (flatLineCycle A B)` (with `c` first and negated signature `-σ_r`), rather than `σ_r` or the reversed order `(flatLineCycle A B, c)`. At `σ = 0, σ_r = 1, σ_c = 1, sign = 1`, `A = (0, 1)`, `B = (3, 5)`, `p = 1`, `L = flatLineCycle A B`, and `w = (-1, -3)`, all incidence, focus, tangency, and `IsLocalExtrPerp` conditions hold along with `IsFocalOrthogonal (-1) 1 1 c L`, while `IsFocalOrthogonal 1 1 1 c L`, `IsFocalOrthogonal 1 1 1 L c`, and `IsFocalOrthogonal (-1) 1 1 L c` all fail. (In the parabolic `σ_r = 0` case, `IsFocalOrthogonal 0 1 1 c L` holds directly.)
    - **Lean witness & repair**: `errata_lemma5_20_focal_counterexample`; repaired in `isPerpendicular_lengthFromFocusSq_and_focalOrthogonal` (`Perpendicularity.lean`).

22. **Lemma 5.7(1) (`parabolic1.tex`, §5.3) — Un-negated perpendicularity vector and reduction sign**
    - **Printed statement**: `d`-perpendicularity to `AB` in the elliptic/hyperbolic case is a multiple of `(σ(v - v')³ - (u - u')²(v + v'(1 - 2 σ σ_c)), σ_c(u - u')³ - (u - u')(v - v')(-2 v' + (v + v') σ_c σ))`, reducing to `(v - v', σ(u - u'))` when `σ σ_c = 1`.
    - **Discrepancy and repair**: Differentiating `ephDistSq` requires negating the first coordinate, giving `ephPerpVec σ σ_c A B = (-K₁, K₂)` (reducing to `(((u - u')² - σ(v - v')²) (v - v'), ((u - u')² - σ(v - v')²) σ_c(u - u'))` when `σ σ_c = 1`, which preserves signs cleanly under `(v - v', σ(u - u'))` since `-(v - v')` vs `+(v - v')` matches `(-(σ(v - v')³ - ...), ...)`). Without negating `K₁`, `(K₁, K₂)` fails both `IsPerpendicular` and `IsLocalExtrPerp` at `(-1, -1)` (`A = (0, 1), B = (1, 2)`) and `(1, -1)` (`A = (0, 2), B = (3, 1)`).
    - **Lean witness & repair**: `errata_lemma5_21_1_counterexample`; repaired in `ephPerpVec`, `ephPerpVec_of_mul_eq_one`, and `isPerpendicular_ephDistSq_iff` (`Perpendicularity.lean`).

23. **Lemma 5.7(1) (`parabolic1.tex`, §5.3) — Stationary inflection point vs. local extremum (`IsLocalExtrPerp`)**
    - **Printed statement**: Multiples of the explicit vector in Lemma 5.7(1) are `d`-perpendicular to `AB` in the local-extremum sense of §5.3 (`IsLocalExtrPerp`).
    - **Discrepancy and repair**: While `ephPerpVec` satisfies first-order perpendicularity (`IsPerpendicular`) whenever `D ≠ 0`, and achieves a local extremum (`IsLocalExtrPerp`) whenever `σ * σ_c = 1` (`isLocalExtrPerp_ephDistSq_of_mul_eq_one`) or the second directional derivative at `0` is nonzero (`isLocalExtrPerp_of_hasDerivAt_second`), in mixed-signature cases `IsPerpendicular` can hold at a strict cubic inflection point where `IsLocalExtrPerp` fails. For `σ = 1, σ_c = 0`, `A = (0, 1)`, `B = (1/6, 3/2)`, and `w = ephPerpVec 1 0 A B = (7/36, 1/4)`, the upper half-plane, nonzero denominator `D = -1/4 ≠ 0`, nonzero `ephPencilFactor`, and `IsPerpendicular` hold, while `ephDistSq 1 0 A (B + t • w) - ephDistSq 1 0 A B = 32 t³ / (81 (t + 2)²)` changes sign across `t = 0`, refuting `IsLocalExtrPerp`.
    - **Lean witness & repair**: `errata_lemma5_21_1_localExtr_counterexample`; repaired in `isPerpendicular_ephDistSq_iff`, `isLocalExtrPerp_ephDistSq_of_mul_eq_one`, and `isLocalExtrPerp_of_hasDerivAt_second` (`Perpendicularity.lean`).

24. **Lemma 5.7(3) (`parabolic1.tex`, §5.3) — Sign reversal in `l_{c_{σ_c}}`-perpendicular vector**
    - **Printed statement**: `l_{c_{σ_c}}`-perpendicularity to `AB` is a multiple of `(σ v' - σ_r v, u - u')`.
    - **Discrepancy and repair**: Differentiating `(u - u')² - σ(v - v')² + 2 σ_r v v' - σ_c v²` at `B` gives perpendicular vectors `(σ_r v - σ v', u - u')` (both in `IsLocalExtrPerp` and `IsPerpendicular`). At `σ = σ_r = σ_c = -1`, `A = (0, 1), B = (1, 2)`, `(σ v' - σ_r v, u - u')` fails both `IsPerpendicular` and `IsLocalExtrPerp`.
    - **Lean witness & repair**: `errata_lemma5_21_3_counterexample`; repaired in `isPerpendicular_lengthFromCenterSq_explicit` (`Perpendicularity.lean`).

25. **Lemma 5.7(4) (`parabolic1.tex`, §5.3) — Sign of first coordinate in `l_{f_{σ_c}}`-perpendicularity**
    - **Printed statement**: `l_{f_{σ_c}}`-perpendicularity to `AB` is a multiple of `(σ v' + p, u - u')`.
    - **Discrepancy and repair**: The directional derivative vanishes along multiples of `(-(σ v' + p), u - u')` (yielding both `IsLocalExtrPerp` and `IsPerpendicular` under the non-degenerate factor condition). At `σ = 0`, both `σ_r = 0` (`A = (0, 1), B = (2, 2)`) and `σ_r = 1` (`A = (0, 1), B = (3, 5)`) refute `(σ v' + p, u - u')`.
    - **Lean witness & repair**: `errata_lemma5_21_4_counterexample`; repaired in `isPerpendicular_lengthFromFocusSq_explicit` (`Perpendicularity.lean`).

26. **Lemma 5.8(p) (`parabolic1.tex`, §5.3) — Swapped vectors in parabolic Euclidean angle bisection**
    - **Printed statement**: In the parabolic case (`σ = 0`), `l_{f_s}`-perpendicularity for `s = 1` (`AB ⊥ CD`, `AB = (u, v)`, `CD = (u', v')`) means that `AB` bisects the angle between `CD` and the vertical direction `(0, 1)`, or analytically `u' u - v' (√(u² + v²) - v) = 0`.
    - **Discrepancy and repair**: The analytic formula `u' u - v' (√(u² + v²) - v) = 0` is equivalent to `(u' u + v' v) / √(u² + v²) = v'`, which expresses that `CD = (u', v')` (not `AB`) bisects the Euclidean angle between `AB = (u, v)` and the vertical direction `(0, 1)`. At `A = (0, 1)`, `AB = (1, 0)`, and `CD = (1, 1)`, `CD` is `l_{f_1}`-perpendicular (`IsLocalExtrPerp`) to `AB` and bisects the angle between `(1, 0)` and `(0, 1)` (`(1·1 + 1·0)/√1 = 1`), whereas `AB` does not bisect the angle between `CD` and `(0, 1)` (`(1·1 + 0·1)/√2 ≠ 0`).
    - **Lean witness & repair**: `errata_lemma5_22p_counterexample`; repaired in `isPerpendicular_parabolic_focus` (`Perpendicularity.lean`).

27. **Lemma 5.8(h) (`parabolic1.tex`, §5.3) — Cycle signature `σ_c = -1` vs `σ_c = 1` in hyperbolic perpendicularity**
    - **Printed statement**: In the hyperbolic case (`σ = 1`), `d`-perpendicularity for `σ_c = -1` reduces analytically to `u' u - v' v = 0`.
    - **Discrepancy and repair**: `u' u - v' v = 0` characterizes `d`-perpendicularity (both `IsPerpendicular` and `IsLocalExtrPerp`) and angle bisection by `u = ±v` in the hyperbolic same-signature case `σ = 1, σ_c = 1` (`ephDistSq 1 1`), not `σ_c = -1`. With `σ = 1, σ_c = -1`, `u' u - v' v = 0` (`u = 2, v = 1, u' = 1, v' = 2`) fails both `IsPerpendicular` and `IsLocalExtrPerp` at `A = (0, 1), B = (2, 2)` and `A = (0, 0), B = (2, 1)`.
    - **Lean witness & repair**: `errata_lemma5_22h_counterexample`; repaired in `isPerpendicular_hyperbolic_same_sig` (`Perpendicularity.lean`).

---

### Section 6: Infinitesimal Scale and Directional Focal Factors (`InfinitesimalCycles.lean`, `ArcLengthPerpendicularity.lean`)

28. **Proposition 6.1 (`parabolic1.tex`, §6.2) — Point-space signature restriction for infinitesimal conformality**
    - **Printed statement**: `SL(2, R)`-action is infinitesimally conformal with respect to length from focus for all combinations of `σ`, `σ_c`, and `σ_r`.
    - **Discrepancy and repair**: `infCycle` has `σ_r`-focus `(u₀, v₀)` and `σ_c`-determinant `-ε²`, independent of `σ`, whereas `moebiusAct σ g` depends on `σ`. For `σ = -1` (`g = subgroupN' (-1)`) and `σ = 1` (`g = subgroupN' (-1/2)`) at `(0, 1)`, the image cycle's focus stays infinitely close to `(0, 1)` while `moebiusAct σ g (0, 1)` moves to `(1/2, 1/2)` and `(-2/3, 4/3)` respectively. Infinitesimal conformality of `infCycle` holds iff `σ = 0`.
    - **Lean witness & repair**: `errata_prop6_8_nonparabolic_counterexample`; repaired in `isSL2InfinitesimallyConformalFocus_iff` (`InfinitesimalCycles.lean`).

29. **§6.2 directional focal-length factor (`parabolic1.tex`, §6.2) — Directional focal-length limit formula**
    - **Printed statement**: `lim_{t → 0} d(g·y₀, g·(y₀ + t y)) / d(y₀, y₀ + t y) = 1 / ((d + c u₀)² + σ c² v₀² - 2 K c v₀ (d + c u₀))`, where `K = u / v`.
    - **Discrepancy and repair**: For the parabolic `l_{f_p}` (`σ = 0, σ_r = 0`) at `g = subgroupA 2 * subgroupN' (5/8)` (`c = -5/4, d = 2`), `y₀ = (0, 1)`, `y = (1, 1)` (`K = 1`), the printed expression equals `1/9`, whereas the squared-length ratio converges to `1/36` and its square root to `1/6`. Setting `P = d + c u₀`, the true `σ = 0` limit is `1 / (|P| * √|P² - 2 K c v₀ P|)` (and `1 / (P² * (P² - 2 K c v₀ P))` for the squared ratio), whereas in the non-parabolic regime (`σ ≠ 0, σ_c ≠ 0, σ_r = 0`) the unsquared ratio converges to `1 / |P² + σ c² v₀² - 2 K c v₀ P|`.
    - **Lean witness & repair**: `errata_eq_focal_length_factor_counterexample`; repaired in `directionalFocalLengthFactor_parabolic` and `directionalFocalLengthFactor_nonparabolic` (`ArcLengthPerpendicularity.lean`).

---

### Section 8: Cayley Transforms (`GlobalCayley.lean`, `ParabolicCayleyInfinitesimal.lean`)

30. **§8.1 hyperbolic Cayley conjugation (`parabolic1.tex`, §8.1) — Hyperbolic Cayley conjugation signs**
    - **Printed statement**: `g_C = (1/2) [[f, h], [h, f]]` with `f = a + d - (b + c) e₁ e₀` and `h = (d - a) e₁ + (b - c) e₀`.
    - **Discrepancy and repair**: Those signs compute `(1/2) C⁻¹ g C` rather than `g_C = (1/2) C g C⁻¹`; the forward conjugation `cayleyConjSL2 1 g` has `f = a + d + (b + c) e₁ e₀` and `h = (a - d) e₁ + (b - c) e₀`. For `g = subgroupN 1`, acting by the printed matrix on `cayleyAct 1 (0, 1) = (0, 0)` gives `(2/3, 1/3)` instead of `cayleyAct 1 (moebiusAct 1 g (0, 1)) = (2/3, -1/3)`.
    - **Lean witness & repair**: `errata_eq_cayley_hyp_counterexample`; repaired in `cayleyConjSL2_hyperbolic_eq` (`GlobalCayley.lean`).

31. **Lemma 8.2(2) (`parabolic1.tex`, §8.2) — Upper half-plane and real-axis image under `P_h` (`σ_c = 1`) for `l_{f_h}`**
    - **Printed statement**: For `σ_c ≠ 0`, `P_{σ_c}` maps `{v = 0}` onto `{l²_{f_h}((0, -1 - σ_c/4), ·) · (-σ_c) = 1}` and `{v > 0}` into `{· < 1}`.
    - **Discrepancy and repair**: For `σ_c² = 1`, the `= 1` boundary formula holds for all `u : ℝ` under the branch choice `sign = -σ_c` (`sign = -1` at `σ_c = 1`), whereas at `σ_c = 1` with `sign = 1` the point `(u, v) = (0, 0)` evaluates to `0 ≠ 1`. Moreover, for the upper half-plane `{v > 0}`, the `l²_{f_h} * (-σ_c) < 1` equivalence holds in `P_e` (`σ_c = -1`) but fails in `P_h` (`σ_c = 1`), where `(0, 1/4)` (`v > 0`) satisfies `l²_{f_h}((0, -5/4), P_1(0, 1/4)) * (-1) = 3/2 ≮ 1` under `sign = -1`.
    - **Lean witness & repair**: `errata_lemma8_2_2_counterexample`; repaired in `parabCayley_unitDisk_hFocus` (`GlobalCayley.lean`).

32. **Lemma 8.2(3) (`parabolic1.tex`, §8.2) — Upper half-plane inequality under `P_h` (`σ_c = 1`) for `l_{f_p}`**
    - **Printed statement**: `P_{σ_c}` maps `{v > 0}` into `{l²_{f_p}((0, -1), (u', v')) · (-σ_c) < 1}`.
    - **Discrepancy and repair**: This holds unconditionally for `P_e` (`σ_c = -1`), whereas for `P_h` (`σ_c = 1`) at `(2, 1)` (`v > 0`, below the parabola `v = u²`), `l²_{f_p}((0, -1), P_1(2, 1)) * (-1) = 4/3 ≮ 1`; for `σ_c = 1` and `v ≠ u²`, `l²_{f_p}((0, -1), P_1 p) * (-1) < 1` holds iff `u = 0 ∨ v < 0 ∨ u² < v`.
    - **Lean witness & repair**: `errata_lemma8_2_3_counterexample`; repaired in `parabCayley_unitDisk_pFocus` (`GlobalCayley.lean`).

33. **Lemma 8.5(e,h) (`parabolic1.tex`, §8.3) — Elliptic reflection matrix `m = 1` vs `m = σ_c`**
    - **Printed statement**: The cycle Cayley transform in the elliptic and hyperbolic cases conjugates by `Ĉ = [[± e₁, 1], [1, ∓ e₁]]` (i.e. `⟨1, 0, ±1, 1⟩`).
    - **Discrepancy and repair**: In the elliptic case (`σ_c = -1`), `⟨1, 0, ±1, 1⟩` has determinant `0` and its matrix squares to `0` (`l² - σ_c n² - k m = 0 - (-1)(1) - 1 = 0`), whereas the unit-cycle reflection `cayleyCycleHat σ_c (-1) = ⟨1, 0, -1, σ_c⟩` (`m = σ_c`) is non-degenerate with determinant `-2 σ_c` and implements `cayleyCycle` when composed with inversion in `⟨1, 0, 0, σ_c⟩`.
    - **Lean witness & repair**: `errata_lemma8_7eh_elliptic_zero_det`; repaired in `cayleyCycle_properties` (`ParabolicCayleyInfinitesimal.lean`).

34. **Lemma 8.5(p) (`parabolic1.tex`, §8.3) — `m`-coordinate shift in parabolic cycle Cayley transform**
    - **Printed statement**: In the parabolic case, `P_{σ_c}` maps `(k, l, n, m)` to `(k - 2 σ_c n, l, n, m + 2 σ_c n)`.
    - **Discrepancy and repair**: Under `(u', v') = (u, v - 1 - σ_c u²)`, the point-cycle incidence identity `Q(P_{σ_c} c, P_{σ_c}(u, v)) = Q(c, (u, v))` uniquely requires `(k - 2 σ_c n, l, n, m - 2 n)` (`-2 n` rather than `+2 σ_c n`). At `(0, 2)` on `c = ⟨0, 0, 1, 4⟩` (`-2 v + 4 = 0`), the printed transform fails incidence for both `σ_c = 0` and `σ_c = 1`.
    - **Lean witness & repair**: `errata_lemma8_7p_counterexample`; repaired in `parabCayleyCycle_properties` (`ParabolicCayleyInfinitesimal.lean`).

35. **Corollary 8.1 (`parabolic1.tex`, §8.3) — Focal-length factor of `2` and vertex ordinate in parabolic Cayley images of `A`- and `K`-orbits**
    - **Printed statement**: (1) `P_e` and `P_h` images of `A`-orbits have focal length `1/2` and vertices on `v = (-x² - 1)/2` and `v = (x² - 1)/2`; (2) `K`-orbits in `P_e` have focal length `< 1/2` and in `P_h` satisfy `1 / f > -2`.
    - **Discrepancy and repair**: By Definition 3.4, a parabola `k u² - 2 l u - 2 n v + m = 0` has focal length `n / (2 k)` (half the `n / k` convention). Under `focalLength`, `A`-orbit images have `|focalLength| = 1/4` (`|2 * focalLength| = 1/2`) and vertices `(±s/2, σ_c (±s/2)² - 1)` on `v = σ_c u² - 1` (the factor-`1/2` vertex formula `v = (σ_c u² - 1)/2` holds neither at `s = 0` nor at `s = 2`); `K`-orbit images satisfy `focalLength < 1/4` in `P_e` and `1 / focalLength = 4(t - 1) > -4` in `P_h` (e.g. `1 / focalLength = -3` at `t = 1/4`), corresponding to `2 * focalLength < 1/2` and `(2 * focalLength)⁻¹ > -2`.
    - **Lean witness & repair**: `errata_cor8_8_1_counterexample`; repaired in `parabCayley_aOrbits_properties` and `parabCayley_kOrbits_focalLength` (`ParabolicCayleyInfinitesimal.lean`).

---

### Domain Disclosures (`OrthogonalityAndInversions.lean`)

36. **Proposition 4.1 (`parabolic1.tex`, §4.1) — Regular-point restriction (`hfin`) in total affine intertwining**
    - **Printed statement**: Any orthogonality-preserving projective map `T : P³ → P³` (`σ ≠ 0`) induces an action on the point space `K × K` intertwining incidence with cycles.
    - **Domain disclosure and formalization**: Because projective maps on `P³` can send specific finite zero-radius cycles `Z^σ(p)` to the cycle at infinity `Z_∞` (`k = 0`, as unit-cycle inversion does at `(0, 0)`), an unguarded total affine map `T_pt : K × K → K × K` preserves point-cycle incidence across all `p : K × K` only under the regular-image hypothesis `hfin : ∀ p, (T [Z^σ(p)]).rep.k ≠ 0`. We formalize both the unguarded pointwise theorem at every regular point `p` where `(T [Z^σ(p.1, -σ p.2)]).rep.k ≠ 0` (`projCycle_intertwines_orthogonality_at`) and the global `K × K` corollary under `hfin` (`projCycle_intertwines_orthogonality`, `OrthogonalityAndInversions.lean`).
