module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Erlangen Program at
   Large-1: Geometry of Invariants", arXiv:math/0512416, https://arxiv.org/abs/math/0512416,
   DOI: https://doi.org/10.3842/SIGMA.2010.076. Original paper copyright (c) 2005 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_math_0512416.OrbitsAndCycles

/-!
# Projective Space of Cycles, SFSCc Matrix Realization, and First Invariants

This module formalizes the remaining cone-generator and cycle-centre results of §2 together with
§3.1–3.2 and the cycle-orthogonality foundation (§4.1, Definition 4.1, Lemmas 4.1–4.2) of Kisil's
*Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416`) under standard Lean
axioms:

1. **Cone generators, `σ̊`-centre, and §2 counterexample witnesses**:
   - Plane section `y = -z` (`coneSection_kOrbit_neg`) and simultaneous cone generator
     (`coneGenerator_same_angle`) crossing elliptic, parabolic, and hyperbolic `K`-orbits at a
     common parameter `ϕ` (completing Lemma 2.4).
   - `cycleCenter` (`σ̊`-centre `(l/k, -σ̊ n/k)`, Definition 2.2) and mirror/midpoint relations.
   - Concrete counterexample witnesses for the minor sign/factor typos in §2
     (`README.md#formalization-notes`).
2. **Projective space of cycles and Schwerdtfeger–Fillmore–Springer–Cnops construction (§3.1)**:
   - `R`-module structure on `CycleCoeffs R`, 4D coordinate equivalence `cycleCoeffsLinearEquiv`,
     genuine projective 3-space `ProjCycle K := Projectivization K (CycleCoeffs K)`, and projective
     `SL(2, K)` action `projCycleAct`.
   - SFSCc matrix map `fscMatrix`, Proposition 3.1 (`sl2ToClifford_conj_fscMatrix`), invariance of
     `realLineCycle` and `K`-orbit cycles (Example 3.1), intertwining Corollary 3.1, and Kirillov's
     self-adjoint matrix realization (`kirillovMatrix`, Remark 3.3).
3. **First cycle invariants and `σ̆`-orthogonality (§3.2 & §4.1)**:
   - Inner `σ̆`-product `cycleInner` and scalar part `cycleInnerRe`, Clifford determinant
     `cycleDet`, `k`- and `det`-normalizations, `σ̊`-focus `cycleFocus`, and `focalLength`.
   - `σ̆`-zero-radius cycles `zeroRadiusCycle` and their geometric implementations
     (`zeroRadiusCycle_implementations_geometry`), forward Möbius conjugation Lemma 3.1
     (`sl2ToClifford_conj_zeroRadiusCycle`) together with a counterexample witness for the inverse
     conjugation typo `g⁻¹ Z g`, self-adjoint cycles `IsSelfAdjointCycle` (Lemma 3.2), and
     `σ̆`-orthogonality `IsCycleOrthogonal` (Definition 4.1, Lemmas 4.1–4.2).

## Main declarations

- `Papers.arxiv_math_0512416.coneGenerator_same_angle`,
  `Papers.arxiv_math_0512416.remark2_2_vectorFields_on_realAxis`,
  `Papers.arxiv_math_0512416.remark2_2_hyperbolic_min_focalLength`,
  `Papers.arxiv_math_0512416.remark2_2_hyperbolic_inv_symmetry`,
  `Papers.arxiv_math_0512416.cycleCenter`,
  `Papers.arxiv_math_0512416.ProjCycle`,
  `Papers.arxiv_math_0512416.projCycleAct`.
- `Papers.arxiv_math_0512416.chiSign`,
  `Papers.arxiv_math_0512416.fscMatrix`,
  `Papers.arxiv_math_0512416.sl2ToClifford_conj_fscMatrix`,
  `Papers.arxiv_math_0512416.kirillovMatrix`.
- `Papers.arxiv_math_0512416.cycleInner`,
  `Papers.arxiv_math_0512416.cycleInnerRe`,
  `Papers.arxiv_math_0512416.cycleDet`,
  `Papers.arxiv_math_0512416.cycleFocus`,
  `Papers.arxiv_math_0512416.focalLength`,
  `Papers.arxiv_math_0512416.zeroRadiusCycle`,
  `Papers.arxiv_math_0512416.zeroRadiusCycle_implementations_geometry`,
  `Papers.arxiv_math_0512416.sl2ToClifford_conj_zeroRadiusCycle`,
  `Papers.arxiv_math_0512416.IsSelfAdjointCycle`,
  `Papers.arxiv_math_0512416.IsCycleOrthogonal`.

## Source correspondence

- `parabolic1.tex`, §2.2–2.3, §3.1–3.2, and §4.1.

## Formalization notes

See `README.md#formalization-notes` for §2 minor typos (`errata_lemma2_5p_counterexample`,
`errata_remark2_7_2_counterexample`, `errata_remark2_9_1_counterexample`,
`errata_section2_3e_radius_counterexample`), the conjugation-order typo `g⁻¹ Z g` vs `g Z g⁻¹`
in Lemma 3.1 (`errata_lemma3_14_inv_conj_counterexample`), and the `σ_c = 0` trace-degeneracy
illustration for Definition 3.6 (`def3_6_parabolic_trace_degeneracy`, illustrating why Definition
3.6 restricts the trace characterization `isSelfAdjointCycle_iff_cycleInnerRe` to `σ_c ≠ 0` while
defining `IsSelfAdjointCycle c := (c.n = 0)` in all signatures).
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Cone Generators (Lemma 2.4) and §2 Discrepancy Counterexamples -/

section ConeGeneratorsAndSection2Errata

/-- Complementary plane section `y = -z` of the right-angle cone family: slicing
`x² + (y - (t + t⁻¹)/2)² - (z - (t - t⁻¹)/2)² = 0` by `y = -z` yields the parabolic `K`-orbit
`x² + 2 t z + 1 = 0` through `(0, -t⁻¹/2)`. -/
theorem coneSection_kOrbit_neg (t x y z : ℝ) (ht : t ≠ 0) (hyz : y = -z) :
    x ^ 2 + (y - (t + t⁻¹) / 2) ^ 2 - (z - (t - t⁻¹) / 2) ^ 2 = 0 ↔
      (x ^ 2 - (0 : ℝ) * z ^ 2) - 2 * z * (((-(t⁻¹ / 2))⁻¹ - 0 * (-(t⁻¹ / 2))) / 2) + 1 = 0 := by
  subst hyz
  have hdiff :
      x ^ 2 + (-z - (t + t⁻¹) / 2) ^ 2 - (z - (t - t⁻¹) / 2) ^ 2 =
        (x ^ 2 - (0 : ℝ) * z ^ 2) -
          2 * z * (((-(t⁻¹ / 2))⁻¹ - 0 * (-(t⁻¹ / 2))) / 2) + 1 := by
    field_simp [ht]
    ring
  rw [hdiff]

/-- Vertex `(0, (t + t⁻¹)/2, (t - t⁻¹)/2)` of the double-sided right-angle cone for `t ≠ 0`. -/
noncomputable def coneVertex (t : ℝ) : ℝ × ℝ × ℝ :=
  (0, (t + t⁻¹) / 2, (t - t⁻¹) / 2)

theorem coneVertex_def (t : ℝ) :
    coneVertex t = (0, (t + t⁻¹) / 2, (t - t⁻¹) / 2) := by rfl

/-- Null generator direction `(2 t sin ϕ cos ϕ, t² sin² ϕ - cos² ϕ, t² sin² ϕ + cos² ϕ)` along
the cone `dx² + dy² - dz² = 0` at Iwasawa angle `ϕ`. -/
noncomputable def coneGenDir (t ϕ : ℝ) : ℝ × ℝ × ℝ :=
  (2 * t * Real.sin ϕ * Real.cos ϕ,
   t ^ 2 * Real.sin ϕ ^ 2 - Real.cos ϕ ^ 2,
   t ^ 2 * Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2)

theorem coneGenDir_def (t ϕ : ℝ) :
    coneGenDir t ϕ =
      (2 * t * Real.sin ϕ * Real.cos ϕ,
       t ^ 2 * Real.sin ϕ ^ 2 - Real.cos ϕ ^ 2,
       t ^ 2 * Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2) := by rfl

/-- Every vector `coneGenDir t ϕ` lies on the null cone `dx² + dy² - dz² = 0`. -/
theorem coneGenDir_null (t ϕ : ℝ) :
    (coneGenDir t ϕ).1 ^ 2 + (coneGenDir t ϕ).2.1 ^ 2 - (coneGenDir t ϕ).2.2 ^ 2 = 0 := by
  simp only [coneGenDir_def]
  ring

/-- For any `t ≠ 0` and angle `ϕ`, the straight line through `coneVertex t` in the null cone
direction `coneGenDir t ϕ` simultaneously meets the elliptic `K`-orbit (`z = 0`), parabolic
`K`-orbit (`y = z`), and hyperbolic `K`-orbit (`y = 0`) at the points produced by
`subgroupK ϕ` (Lemma 2.4, `parabolic1.tex:1434`). -/
theorem coneGenerator_same_angle (t ϕ : ℝ) (ht : t ≠ 0)
    (hDe : Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 * t ^ 2 ≠ 0)
    (hDp : Real.cos ϕ ≠ 0)
    (hDh : Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 * t ^ 2 ≠ 0) :
    let pe := moebiusAct (-1 : ℝ) (subgroupK ϕ) (0, t)
    let pp := moebiusAct (0 : ℝ) (subgroupK ϕ) (0, t / 2)
    let ph := moebiusAct (1 : ℝ) (subgroupK ϕ) (0, t)
    (∃ te : ℝ, (pe.1, pe.2, (0 : ℝ)) = coneVertex t + te • coneGenDir t ϕ) ∧
    (∃ tp : ℝ, (pp.1, pp.2, pp.2) = coneVertex t + tp • coneGenDir t ϕ) ∧
    (∃ th : ℝ, (ph.1, (0 : ℝ), ph.2) = coneVertex t + th • coneGenDir t ϕ) := by
  have hsc : Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 = 1 := Real.cos_sq_add_sin_sq ϕ
  have hDp2 : Real.cos ϕ ^ 2 ≠ 0 := pow_ne_zero 2 hDp
  have hDh' : Real.cos ϕ ^ 2 - t ^ 2 * Real.sin ϕ ^ 2 ≠ 0 := fun h => hDh (by linarith)
  have hDh'' : -(t ^ 2 * Real.sin ϕ ^ 2) + Real.cos ϕ ^ 2 ≠ 0 := fun h => hDh (by linarith)
  refine ⟨⟨(1 - t ^ 2) / (2 * t * (Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 * t ^ 2)), ?_⟩,
          ⟨1 / (2 * t * Real.cos ϕ ^ 2), ?_⟩,
          ⟨(1 + t ^ 2) / (2 * t * (Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 * t ^ 2)), ?_⟩⟩
  · ext
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_fst]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (-1 : ℝ) * (-Real.sin ϕ * t) ^ 2 =
          Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 * t ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDe]
      ring
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_snd]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (-1 : ℝ) * (-Real.sin ϕ * t) ^ 2 =
          Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 * t ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDe]
      nlinarith [hsc]
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      field_simp [ht, hDe]
      ring
  · ext
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_fst]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (0 : ℝ) * (-Real.sin ϕ * (t / 2)) ^ 2 =
          Real.cos ϕ ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDp2]
      ring
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_snd]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (0 : ℝ) * (-Real.sin ϕ * (t / 2)) ^ 2 =
          Real.cos ϕ ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDp2]
      nlinarith [hsc]
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_snd]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (0 : ℝ) * (-Real.sin ϕ * (t / 2)) ^ 2 =
          Real.cos ϕ ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDp2]
      nlinarith [hsc]
  · ext
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_fst]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (1 : ℝ) * (-Real.sin ϕ * t) ^ 2 =
          Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 * t ^ 2 := by ring
      rw [hd]
      field_simp [ht, hDh]
      ring
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      have hd2 : Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 * t ^ 2 =
          Real.cos ϕ ^ 2 - t ^ 2 * Real.sin ϕ ^ 2 := by ring
      rw [hd2]
      field_simp [ht, hDh', hDh'']
      ring
    · rw [coneVertex_def, coneGenDir_def]; dsimp
      rw [moebiusAct_subgroupK_snd]
      have hd : (-Real.sin ϕ * 0 + Real.cos ϕ) ^ 2 - (1 : ℝ) * (-Real.sin ϕ * t) ^ 2 =
          Real.cos ϕ ^ 2 - t ^ 2 * Real.sin ϕ ^ 2 := by ring
      have hd2 : Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 * t ^ 2 =
          Real.cos ϕ ^ 2 - t ^ 2 * Real.sin ϕ ^ 2 := by ring
      rw [hd, hd2]
      field_simp [ht, hDh', hDh'']
      nlinarith [hsc]

/-- Remark 2.2(1) (`parabolic1.tex:1455–1460`): the three derived vector fields `dK_e`, `dK_p`,
and `dK_h` coincide on the real axis `v = 0`, where the planes `z = 0`, `y = ±z`, and `y = 0`
all intersect along `{y = 0, z = 0}`. -/
theorem remark2_2_vectorFields_on_realAxis (u : ℝ) :
    (∀ σ : ℝ, HasDerivAt (fun ϕ => moebiusAct σ (subgroupK ϕ) (u, 0)) (u ^ 2 + 1, 0) 0) ∧
      (∀ y z : ℝ, (z = 0 ∧ (y = z ∨ y = -z) ∧ y = 0) ↔ y = 0 ∧ z = 0) := by
  refine ⟨fun σ => ?_, fun y z => ?_⟩
  · simpa using hasDerivAt_moebiusAct_subgroupK σ (u, 0)
  · constructor
    · rintro ⟨hz, _, hy⟩; exact ⟨hy, hz⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl rfl, rfl⟩

/-- Remark 2.2(2) (`parabolic1.tex:1461–1465`): among hyperbolic `K`-orbits through `(0, v)`
(`v > 0`), the orbit through `(0, 1)` minimizes both the focal length parameter
`p = (v² + 1) / (√2 v)` (at `√2`) and the cone-vertex distance `(v + v⁻¹)/2` from `y = 0`
(at `1`). -/
theorem remark2_2_hyperbolic_min_focalLength {v : ℝ} (hv : 0 < v) :
    let p := (v ^ 2 + 1) / (Real.sqrt 2 * v)
    let d := (v + v⁻¹) / 2
    Real.sqrt 2 ≤ p ∧ (p = Real.sqrt 2 ↔ v = 1) ∧
      1 ≤ d ∧ (d = 1 ↔ v = 1) := by
  intro p d
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_diff : p - Real.sqrt 2 = (v - 1) ^ 2 / (Real.sqrt 2 * v) := by
    simp only [p]; field_simp [hv.ne', hrt.ne']
    calc (v ^ 2 + 1 - v * Real.sqrt 2 ^ 2)
        = v ^ 2 + 1 - v * 2 := by rw [hsq2]
      _ = (v - 1) ^ 2 := by ring
  have hd_diff : d - 1 = (v - 1) ^ 2 / (2 * v) := by
    simp only [d]; field_simp [hv.ne']; ring
  have hp_ge : Real.sqrt 2 ≤ p := by
    have : 0 ≤ (v - 1) ^ 2 / (Real.sqrt 2 * v) := by positivity
    linarith [hp_diff]
  have hd_ge : 1 ≤ d := by
    have : 0 ≤ (v - 1) ^ 2 / (2 * v) := by positivity
    linarith [hd_diff]
  refine ⟨hp_ge, ?_, hd_ge, ?_⟩
  · constructor
    · intro hp_eq
      have hdiv0 : (v - 1) ^ 2 / (Real.sqrt 2 * v) = 0 := by linarith [hp_diff]
      rw [div_eq_zero_iff] at hdiv0
      have hsq0 : (v - 1) ^ 2 = 0 := hdiv0.resolve_right (mul_ne_zero hrt.ne' hv.ne')
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl
      have : p - Real.sqrt 2 = 0 := by rw [hp_diff]; ring
      linarith
  · constructor
    · intro hd_eq
      have hdiv0 : (v - 1) ^ 2 / (2 * v) = 0 := by linarith [hd_diff]
      rw [div_eq_zero_iff] at hdiv0
      have hsq0 : (v - 1) ^ 2 = 0 := hdiv0.resolve_right (mul_ne_zero two_ne_zero hv.ne')
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl
      have : d - 1 = 0 := by rw [hd_diff]; ring
      linarith

/-- Remark 2.2(3) (`parabolic1.tex:1466–1473`): for `v ≠ 0`, hyperbolic `K`-orbits through
`(0, v)` and `(0, v⁻¹)` have the same focal parameter `p` and cone distance `d = (v + v⁻¹)/2`,
and the hyperbolas through `(0, v)` and `(0, -v⁻¹)` lie on the same double-sided cone
`x² + (y - (v + v⁻¹)/2)² - (z - (v - v⁻¹)/2)² = 0` sliced by `y = 0`. -/
theorem remark2_2_hyperbolic_inv_symmetry {v : ℝ} (hv : v ≠ 0) :
    ((v⁻¹ ^ 2 + 1) / (Real.sqrt 2 * v⁻¹) = (v ^ 2 + 1) / (Real.sqrt 2 * v)) ∧
      ((v⁻¹ + (v⁻¹)⁻¹) / 2 = (v + v⁻¹) / 2) ∧
      ((0 : ℝ) ^ 2 + (0 - (v + v⁻¹) / 2) ^ 2 - (v - (v - v⁻¹) / 2) ^ 2 = 0 ∧
       (0 : ℝ) ^ 2 + (0 - (v + v⁻¹) / 2) ^ 2 - (-v⁻¹ - (v - v⁻¹) / 2) ^ 2 = 0) ∧
      (∀ x z : ℝ,
        ((x ^ 2 - (1 : ℝ) * z ^ 2) - 2 * z * ((v⁻¹ - (1 : ℝ) * v) / 2) + 1 = 0) ↔
        ((x ^ 2 - (1 : ℝ) * z ^ 2) - 2 * z * (((-v⁻¹)⁻¹ - (1 : ℝ) * (-v⁻¹)) / 2) + 1 = 0)) := by
  have hrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun x z => ?_⟩
  · field_simp [hv, hrt]; ring
  · rw [inv_inv, add_comm]
  · field_simp [hv]; ring
  · field_simp [hv]; ring
  · have hlin : (-v⁻¹)⁻¹ - (1 : ℝ) * (-v⁻¹) = v⁻¹ - (1 : ℝ) * v := by rw [inv_neg, inv_inv]; ring
    rw [hlin]

/-- Counterexample witness for the unparenthesized parabolic directrix `v - v⁻¹/2` versus
`(v - v⁻¹)/2`: at `v = 2`, the vertex `(0, 1)` of the parabolic `K`-orbit `x² - y + 1 = 0` has
squared distance `1/16` to the focus `(0, 5/4)` and `1/16` to the true directrix `y = (v - v⁻¹)/2`
(`3/4`), whereas its squared distance to `y = v - v⁻¹/2` (`7/4`) is `9/16 ≠ 1/16`. -/
theorem errata_lemma2_5p_counterexample :
    let v : ℝ := 2
    let x : ℝ := 0
    let y : ℝ := v / 2
    (x ^ 2 - (0 : ℝ) * y ^ 2) - 2 * y * (((v / 2)⁻¹ - 0 * (v / 2)) / 2) + 1 = 0 ∧
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 = (y - (v - v⁻¹) / 2) ^ 2 ∧
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 ≠ (y - (v - v⁻¹ / 2)) ^ 2 := by
  norm_num

/-- Counterexample witness for the `z²` sign (`+ z²` vs `- z²` at `t = 1`) in the conic section
equation: the plane `y = 0` misses `x² + (y - 1)² + z² = 0` completely, whereas
`x² + (y - 1)² - z² = 0` meets `y = 0` in the hyperbola passing through `(0, 0, 1)`. -/
theorem errata_remark2_7_2_counterexample :
    (∀ x z : ℝ, x ^ 2 + ((0 : ℝ) - 1) ^ 2 + z ^ 2 ≠ 0) ∧
      (0 : ℝ) ^ 2 + ((0 : ℝ) - 1) ^ 2 - (1 : ℝ) ^ 2 = 0 := by
  refine ⟨fun x z h => ?_, by norm_num⟩
  nlinarith [sq_nonneg x, sq_nonneg z]

/-- Counterexample witness for the `(1, 0)`-entry sign of `sl2ToClifford` on the `e₁`-stabilizer
`fixSubgroupMat σ a b hab` (`a² - σ b² = 1`), which gives `+b e₀` (not `-b e₀`); for
`σ = -1, a = 0, b = 1`, a matrix with `(1, 0)`-entry `-b e₀` corresponds to `[[0, 1], [1, 0]]` of
determinant `-1 ≠ 1`. -/
theorem errata_remark2_9_1_counterexample :
    sl2ToClifford (-1 : ℝ) (fixSubgroupMat (-1 : ℝ) 0 1 (by norm_num)) 1 0 = e₀ ℝ (-1) ∧
      e₀ ℝ (-1) ≠ -e₀ ℝ (-1) ∧
      Matrix.det !![(0 : ℝ), 1; 1, 0] ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h10 : (fixSubgroupMat (-1 : ℝ) 0 1 (by norm_num)).1 1 0 = -1 := by rfl
    rw [sl2ToClifford_def]
    simp [h10]
  · intro h
    have h0 := congrArg cliffE0 h
    simp at h0
    linarith
  · norm_num [Matrix.det_fin_two_of]

/-- Counterexample witness for the elliptic squared radius expression `m - (l² + n²)/k` versus
`(l² + n² - k m)/k²`: the circle `c = ⟨2, 0, 0, -2⟩` (`2(u² + v²) - 2 = 0`, unit circle) passes
through `(1, 0)` with squared radius `1 = (l² + n² - k m)/k²`, whereas
`m - (l² + n²)/k = -2 ≠ 1`. -/
theorem errata_section2_3e_radius_counterexample :
    let c : CycleCoeffs ℝ := ⟨2, 0, 0, -2⟩
    cycleQuadric (-1 : ℝ) c (1, 0) = 0 ∧
      ((1 : ℝ) - c.l / c.k) ^ 2 + ((0 : ℝ) - c.n / c.k) ^ 2 =
        (c.l ^ 2 + c.n ^ 2 - c.k * c.m) / c.k ^ 2 ∧
      c.m - (c.l ^ 2 + c.n ^ 2) / c.k ≠ (c.l ^ 2 + c.n ^ 2 - c.k * c.m) / c.k ^ 2 := by
  norm_num [cycleQuadric_def]

end ConeGeneratorsAndSection2Errata

/-! ### 2. Linear and Projective Space of Cycles, and `σ̊`-Centre -/

section CycleModuleAndProjectivization

instance {R : Type*} [Zero R] : Zero (CycleCoeffs R) := ⟨⟨0, 0, 0, 0⟩⟩
instance {R : Type*} [Add R] : Add (CycleCoeffs R) :=
  ⟨fun c d => ⟨c.k + d.k, c.l + d.l, c.n + d.n, c.m + d.m⟩⟩
instance {R : Type*} [Neg R] : Neg (CycleCoeffs R) :=
  ⟨fun c => ⟨-c.k, -c.l, -c.n, -c.m⟩⟩
instance {R : Type*} [Sub R] : Sub (CycleCoeffs R) :=
  ⟨fun c d => ⟨c.k - d.k, c.l - d.l, c.n - d.n, c.m - d.m⟩⟩
instance {S R : Type*} [SMul S R] : SMul S (CycleCoeffs R) :=
  ⟨fun r c => ⟨r • c.k, r • c.l, r • c.n, r • c.m⟩⟩

@[simp] theorem CycleCoeffs.zero_k {R : Type*} [Zero R] : (0 : CycleCoeffs R).k = 0 := by rfl
@[simp] theorem CycleCoeffs.zero_l {R : Type*} [Zero R] : (0 : CycleCoeffs R).l = 0 := by rfl
@[simp] theorem CycleCoeffs.zero_n {R : Type*} [Zero R] : (0 : CycleCoeffs R).n = 0 := by rfl
@[simp] theorem CycleCoeffs.zero_m {R : Type*} [Zero R] : (0 : CycleCoeffs R).m = 0 := by rfl

@[simp] theorem CycleCoeffs.add_k {R : Type*} [Add R] (c d : CycleCoeffs R) :
    (c + d).k = c.k + d.k := by rfl
@[simp] theorem CycleCoeffs.add_l {R : Type*} [Add R] (c d : CycleCoeffs R) :
    (c + d).l = c.l + d.l := by rfl
@[simp] theorem CycleCoeffs.add_n {R : Type*} [Add R] (c d : CycleCoeffs R) :
    (c + d).n = c.n + d.n := by rfl
@[simp] theorem CycleCoeffs.add_m {R : Type*} [Add R] (c d : CycleCoeffs R) :
    (c + d).m = c.m + d.m := by rfl

@[simp] theorem CycleCoeffs.neg_k {R : Type*} [Neg R] (c : CycleCoeffs R) : (-c).k = -c.k := by rfl
@[simp] theorem CycleCoeffs.neg_l {R : Type*} [Neg R] (c : CycleCoeffs R) : (-c).l = -c.l := by rfl
@[simp] theorem CycleCoeffs.neg_n {R : Type*} [Neg R] (c : CycleCoeffs R) : (-c).n = -c.n := by rfl
@[simp] theorem CycleCoeffs.neg_m {R : Type*} [Neg R] (c : CycleCoeffs R) : (-c).m = -c.m := by rfl

@[simp] theorem CycleCoeffs.sub_k {R : Type*} [Sub R] (c d : CycleCoeffs R) :
    (c - d).k = c.k - d.k := by rfl
@[simp] theorem CycleCoeffs.sub_l {R : Type*} [Sub R] (c d : CycleCoeffs R) :
    (c - d).l = c.l - d.l := by rfl
@[simp] theorem CycleCoeffs.sub_n {R : Type*} [Sub R] (c d : CycleCoeffs R) :
    (c - d).n = c.n - d.n := by rfl
@[simp] theorem CycleCoeffs.sub_m {R : Type*} [Sub R] (c d : CycleCoeffs R) :
    (c - d).m = c.m - d.m := by rfl

@[simp] theorem CycleCoeffs.smul_k {S R : Type*} [SMul S R] (r : S) (c : CycleCoeffs R) :
    (r • c).k = r • c.k := by rfl
@[simp] theorem CycleCoeffs.smul_l {S R : Type*} [SMul S R] (r : S) (c : CycleCoeffs R) :
    (r • c).l = r • c.l := by rfl
@[simp] theorem CycleCoeffs.smul_n {S R : Type*} [SMul S R] (r : S) (c : CycleCoeffs R) :
    (r • c).n = r • c.n := by rfl
@[simp] theorem CycleCoeffs.smul_m {S R : Type*} [SMul S R] (r : S) (c : CycleCoeffs R) :
    (r • c).m = r • c.m := by rfl

instance {R : Type*} [AddCommGroup R] : AddCommGroup (CycleCoeffs R) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {R : Type*} [Semiring R] {M : Type*} [AddCommGroup M] [Module R M] :
    Module R (CycleCoeffs M) where
  one_smul a := by ext <;> exact one_smul R _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul R _

/-- Canonical `R`-linear isomorphism identifying `CycleCoeffs R` with `Fin 4 → R`. -/
def cycleCoeffsLinearEquiv (R : Type*) [CommRing R] : CycleCoeffs R ≃ₗ[R] (Fin 4 → R) where
  toFun c := ![c.k, c.l, c.n, c.m]
  map_add' a b := by
    ext i
    fin_cases i <;> simp
  map_smul' r a := by
    ext i
    fin_cases i <;> simp
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv c := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- The projective 3-space `ℙ³(K)` of cycles over a field `K`. -/
abbrev ProjCycle (K : Type*) [Field K] : Type _ :=
  Projectivization K (CycleCoeffs K)

@[simp]
theorem cycleQuadric_smul {R : Type*} [CommRing R] (σ r : R) (c : CycleCoeffs R) (p : R × R) :
    cycleQuadric σ (r • c) p = r * cycleQuadric σ c p := by
  simp only [cycleQuadric_def, CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
    CycleCoeffs.smul_m, smul_eq_mul]
  ring

/-- Well-defined zero locus of a projective cycle `[c] ∈ ℙ³(K)` in `K × K`. -/
def projCycleLocus {K : Type*} [Field K] (σ : K) (q : ProjCycle K) : Set (K × K) :=
  {p | cycleQuadric σ q.rep p = 0}

theorem mem_projCycleLocus_iff_mk {K : Type*} [Field K] (σ : K) (c : CycleCoeffs K)
    (hc : c ≠ 0) (p : K × K) :
    p ∈ projCycleLocus σ (Projectivization.mk K c hc) ↔ cycleQuadric σ c p = 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K c hc
  change cycleQuadric σ (Projectivization.mk K c hc).rep p = 0 ↔ cycleQuadric σ c p = 0
  rw [← hu, Units.smul_def, cycleQuadric_smul, mul_eq_zero]
  simp [Units.ne_zero u]

@[simp]
theorem transformCycleCoeffs_one {R : Type*} [CommRing R] (c : CycleCoeffs R) :
    transformCycleCoeffs c 1 = c := by
  ext <;> simp

theorem transformCycleCoeffs_mul {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) R) :
    transformCycleCoeffs (transformCycleCoeffs c g₂) g₁ = transformCycleCoeffs c (g₁ * g₂) := by
  ext <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

@[simp]
theorem transformCycleCoeffs_add {R : Type*} [CommRing R] (c d : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    transformCycleCoeffs (c + d) g = transformCycleCoeffs c g + transformCycleCoeffs d g := by
  ext <;> simp <;> ring

@[simp]
theorem transformCycleCoeffs_smul {R : Type*} [CommRing R] (r : R) (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    transformCycleCoeffs (r • c) g = r • transformCycleCoeffs c g := by
  ext <;> simp [smul_eq_mul] <;> ring

@[simp]
theorem transformCycleCoeffs_zero {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    transformCycleCoeffs (0 : CycleCoeffs R) g = 0 := by
  ext <;> simp

theorem transformCycleCoeffs_ne_zero {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) {c : CycleCoeffs R} (hc : c ≠ 0) :
    transformCycleCoeffs c g ≠ 0 := by
  intro h
  apply hc
  rw [← transformCycleCoeffs_one c, ← inv_mul_cancel g, ← transformCycleCoeffs_mul, h,
    transformCycleCoeffs_zero]

/-- `R`-linear automorphism of `CycleCoeffs R` induced by `g ∈ SL(2, R)`. -/
def transformCycleCoeffsEquiv {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) : CycleCoeffs R ≃ₗ[R] CycleCoeffs R where
  toFun c := transformCycleCoeffs c g
  map_add' a b := transformCycleCoeffs_add a b g
  map_smul' r a := transformCycleCoeffs_smul r a g
  invFun c := transformCycleCoeffs c g⁻¹
  left_inv c := by
    dsimp
    rw [transformCycleCoeffs_mul, inv_mul_cancel, transformCycleCoeffs_one]
  right_inv c := by
    dsimp
    rw [transformCycleCoeffs_mul, mul_inv_cancel, transformCycleCoeffs_one]

@[simp]
theorem transformCycleCoeffsEquiv_apply {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (c : CycleCoeffs R) :
    transformCycleCoeffsEquiv g c = transformCycleCoeffs c g := by rfl

/-- Projective action of `SL(2, K)` on `ProjCycle K = ℙ³(K)`. -/
def projCycleAct {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ProjCycle K → ProjCycle K :=
  Projectivization.map (transformCycleCoeffsEquiv g).toLinearMap
    (transformCycleCoeffsEquiv g).injective

@[simp]
theorem projCycleAct_mk {K : Type*} [Field K] (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (c : CycleCoeffs K) (hc : c ≠ 0) :
    projCycleAct g (Projectivization.mk K c hc) =
      Projectivization.mk K (transformCycleCoeffs c g) (transformCycleCoeffs_ne_zero g hc) := by rfl

/-- `σ̊`-centre `(l/k, -σ̊ n/k)` of a cycle `c = (k, l, n, m)` (Definition 2.2,
`parabolic1.tex:1648`). -/
def cycleCenter {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) : K × K :=
  (c.l / c.k, -σ_r * c.n / c.k)

theorem cycleCenter_def {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    cycleCenter σ_r c = (c.l / c.k, -σ_r * c.n / c.k) := by rfl

@[simp]
theorem cycleCenter_fst {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    (cycleCenter σ_r c).1 = c.l / c.k := by rfl

@[simp]
theorem cycleCenter_snd {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    (cycleCenter σ_r c).2 = -σ_r * c.n / c.k := by rfl

theorem cycleCenter_smul {K : Type*} [Field K] (σ_r : K) {r : K} (hr : r ≠ 0)
    (c : CycleCoeffs K) :
    cycleCenter σ_r (r • c) = cycleCenter σ_r c := by
  ext
  · simp [mul_div_mul_left _ _ hr]
  · simp only [cycleCenter_snd, CycleCoeffs.smul_n, CycleCoeffs.smul_k, smul_eq_mul]
    rw [show -σ_r * (r * c.n) = r * (-σ_r * c.n) by ring, mul_div_mul_left _ _ hr]

/-- Geometric relation between `e`-centre, `p`-centre, and `h`-centre (Definition 2.2,
§3.1 text at `parabolic1.tex:1970–1972`):
`(l/k, n/k)` and `(l/k, -n/k)` are mirror reflections in `v = 0`, with `(l/k, 0)` as midpoint. -/
theorem cycleCenter_eph_reflection_midpoint {K : Type*} [Field K] [NeZero (2 : K)]
    (c : CycleCoeffs K) :
    cycleCenter (1 : K) c = ((cycleCenter (-1 : K) c).1, -(cycleCenter (-1 : K) c).2) ∧
      cycleCenter (0 : K) c =
        (((cycleCenter (-1 : K) c).1 + (cycleCenter (1 : K) c).1) / 2,
         ((cycleCenter (-1 : K) c).2 + (cycleCenter (1 : K) c).2) / 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  refine ⟨?_, ?_⟩
  · ext
    · simp [cycleCenter_def]
    · simp only [cycleCenter_def]
      ring
  · ext
    · simp only [cycleCenter_def]
      field_simp [h2]
      ring
    · simp only [cycleCenter_def]
      ring

end CycleModuleAndProjectivization

/-! ### 3. Fillmore–Springer–Cnops Matrix Realization (§3.1) -/

section FSCcRealization

/-- Heaviside sign function `χ(t) = -1` for `t < 0` and `χ(t) = 1` for `t ≥ 0`
(Eq. (4.6), `parabolic1.tex:2419`). -/
noncomputable def chiSign (t : ℝ) : ℝ :=
  if t < 0 then -1 else 1

theorem chiSign_def (t : ℝ) : chiSign t = if t < 0 then -1 else 1 := by rfl

@[simp] theorem chiSign_neg_one : chiSign (-1) = -1 := by norm_num [chiSign]
@[simp] theorem chiSign_zero : chiSign 0 = 1 := by norm_num [chiSign]
@[simp] theorem chiSign_one : chiSign 1 = 1 := by norm_num [chiSign]
@[simp] theorem chiSign_sq (t : ℝ) : chiSign t ^ 2 = 1 := by
  simp only [chiSign]
  split_ifs <;> norm_num

/-- Fillmore–Springer–Cnops `2 × 2` Clifford matrix `C^s_{σ̆}` of a cycle `c = (k, l, n, m)` in
`M₂(Cl(σ̆))` (Definition 3.1, Eq. (3.1),
Eq. (3.2), `parabolic1.tex:1750,1763,1771`):
`[[l e₀ + s n e₁, m], [k, -(l e₀ + s n e₁)]]`. -/
def fscMatrix {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    Matrix (Fin 2) (Fin 2) (EPHClifford R σ_c) :=
  !![c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c, algebraMap R (EPHClifford R σ_c) c.m;
     algebraMap R (EPHClifford R σ_c) c.k, -(c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c)]

theorem fscMatrix_def {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    fscMatrix σ_c s c =
      !![c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c, algebraMap R (EPHClifford R σ_c) c.m;
         algebraMap R (EPHClifford R σ_c) c.k, -(c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c)] := by rfl

@[simp]
theorem fscMatrix_zero {R : Type*} [CommRing R] (σ_c s : R) :
    fscMatrix σ_c s (0 : CycleCoeffs R) = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [fscMatrix_def]

@[simp]
theorem fscMatrix_add {R : Type*} [CommRing R] (σ_c s : R) (c d : CycleCoeffs R) :
    fscMatrix σ_c s (c + d) = fscMatrix σ_c s c + fscMatrix σ_c s d := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (apply ephClifford_ext <;> simp [fscMatrix_def] <;> ring)

@[simp]
theorem fscMatrix_smul {R : Type*} [CommRing R] (σ_c s r : R) (c : CycleCoeffs R) :
    fscMatrix σ_c s (r • c) = r • fscMatrix σ_c s c := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · apply ephClifford_ext <;> simp [fscMatrix_def, smul_eq_mul]
    ring
  · apply ephClifford_ext <;> simp [fscMatrix_def, smul_eq_mul]
  · apply ephClifford_ext <;> simp [fscMatrix_def, smul_eq_mul]
  · apply ephClifford_ext <;> simp [fscMatrix_def, smul_eq_mul]
    ring

/-- Injectivity of the FSCc matrix map `M` whenever `s ≠ 0` over a field `K` (Definition 3.1, Eq.
(3.2), `parabolic1.tex:1750,1771`). -/
theorem fscMatrix_injective {K : Type*} [Field K] (σ_c : K) {s : K} (hs : s ≠ 0) :
    Function.Injective (fscMatrix σ_c s) := by
  intro c₁ c₂ h
  have h10 := congrArg cliffRe (congrFun (congrFun h 1) 0)
  have h01 := congrArg cliffRe (congrFun (congrFun h 0) 1)
  have h00_0 := congrArg cliffE0 (congrFun (congrFun h 0) 0)
  have h00_1 := congrArg cliffE1 (congrFun (congrFun h 0) 0)
  simp only [fscMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, cliffRe_algebraMap, map_add, map_smul,
    cliffE0_e₀, cliffE0_e₁, cliffE1_e₀, cliffE1_e₁, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at h10 h01 h00_0 h00_1
  ext
  · exact h10
  · exact h00_0
  · exact mul_left_cancel₀ hs h00_1
  · exact h01

/-- Bilinear Clifford matrix factorization (Eq. (3.1), `parabolic1.tex:1763`):
`(1, w) * [[L, M], [K, -L]] * (w, 1)^T = w K w + L w - w L + M`. -/
theorem fscMatrix_quadric_factorization {R : Type*} [CommRing R] {σ : R}
    (w K L M : EPHClifford R σ) :
    (!![(1 : EPHClifford R σ), w] * !![L, M; K, -L] * !![w; (1 : EPHClifford R σ)]) 0 0 =
      w * K * w + L * w - w * L + M := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one,
    mul_neg, add_mul]
  abel

/-- Clifford matrix conjugation covariance (Proposition 3.1,
Eq. (3.4), Eq. (3.5), `parabolic1.tex:1831,1837,1843`):
for every commutative ring `R`, `σ_c, s : R`, `c : CycleCoeffs R`, and `g ∈ SL(2, R)`, conjugating
`fscMatrix σ_c s c` by `sl2ToClifford σ_c g` produces
`fscMatrix σ_c s (transformCycleCoeffs c g)`. -/
theorem sl2ToClifford_conj_fscMatrix {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ_c g * fscMatrix σ_c s c * sl2ToClifford σ_c g⁻¹ =
      fscMatrix σ_c s (transformCycleCoeffs c g) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  rw [sl2ToClifford_inv σ_c g, sl2ToClifford_def σ_c g, fscMatrix_def, fscMatrix_def]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · dsimp [Matrix.mul_apply, Fin.sum_univ_two]
    apply ephClifford_ext
    · simp
    · simp; ring
    · simp; linear_combination s * c.n * hdet
    · simp
  · dsimp [Matrix.mul_apply, Fin.sum_univ_two]
    apply ephClifford_ext <;> simp <;> ring
  · dsimp [Matrix.mul_apply, Fin.sum_univ_two]
    apply ephClifford_ext <;> simp <;> ring
  · dsimp [Matrix.mul_apply, Fin.sum_univ_two]
    apply ephClifford_ext
    · simp
    · simp; ring
    · simp; linear_combination -s * c.n * hdet
    · simp

/-- The horizontal real-axis cycle `R = (0, 0, 1, 0)` representing `v = 0` (Example 3.1(1),
`parabolic1.tex:1874,1879`). -/
def realLineCycle (R : Type*) [CommRing R] : CycleCoeffs R :=
  ⟨0, 0, 1, 0⟩

@[simp] theorem realLineCycle_k (R : Type*) [CommRing R] : (realLineCycle R).k = 0 := by rfl
@[simp] theorem realLineCycle_l (R : Type*) [CommRing R] : (realLineCycle R).l = 0 := by rfl
@[simp] theorem realLineCycle_n (R : Type*) [CommRing R] : (realLineCycle R).n = 1 := by rfl
@[simp] theorem realLineCycle_m (R : Type*) [CommRing R] : (realLineCycle R).m = 0 := by rfl

theorem fscMatrix_realLineCycle {R : Type*} [CommRing R] (σ_c s : R) :
    fscMatrix σ_c s (realLineCycle R) = !![s • e₁ R σ_c, 0; 0, -(s • e₁ R σ_c)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [fscMatrix_def]

@[simp]
theorem transformCycleCoeffs_realLineCycle {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    transformCycleCoeffs (realLineCycle R) g = realLineCycle R := by
  ext <;> simp

/-- `SL(2, R)`-conjugation invariance of the real-line FSCc matrix `[[s e₁, 0], [0, -s e₁]]`
(Example 3.1(1), Remark 3.2,
`parabolic1.tex:1874,1879,1925`). -/
theorem sl2ToClifford_conj_realLineCycle {R : Type*} [CommRing R] (σ_c s : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ_c g * fscMatrix σ_c s (realLineCycle R) * sl2ToClifford σ_c g⁻¹ =
      fscMatrix σ_c s (realLineCycle R) := by
  rw [sl2ToClifford_conj_fscMatrix, transformCycleCoeffs_realLineCycle]

/-- Cycle `(1, 0, (t⁻¹ - σ t)/2, 1)` of the `K`-orbit passing through `(0, t)` (Example 3.1(2),
`parabolic1.tex:1874,1908`). -/
@[expose]
noncomputable def kOrbitCycle (σ t : ℝ) : CycleCoeffs ℝ :=
  ⟨1, 0, (t⁻¹ - σ * t) / 2, 1⟩

@[simp]
theorem transformCycleCoeffs_kOrbitCycle_subgroupK (σ t ϕ : ℝ) :
    transformCycleCoeffs (kOrbitCycle σ t) (subgroupK ϕ) = kOrbitCycle σ t := by
  have hsc : Real.cos ϕ ^ 2 + Real.sin ϕ ^ 2 = 1 := Real.cos_sq_add_sin_sq ϕ
  have h00 : (subgroupK ϕ).1 0 0 = Real.cos ϕ := by rfl
  have h01 : (subgroupK ϕ).1 0 1 = Real.sin ϕ := by rfl
  have h10 : (subgroupK ϕ).1 1 0 = -Real.sin ϕ := by rfl
  have h11 : (subgroupK ϕ).1 1 1 = Real.cos ϕ := by rfl
  ext
  · simp only [transformCycleCoeffs_k, kOrbitCycle, h10, h11]
    linear_combination hsc
  · simp only [transformCycleCoeffs_l, kOrbitCycle, h00, h01, h10, h11]
    ring
  · simp [kOrbitCycle]
  · simp only [transformCycleCoeffs_m, kOrbitCycle, h00, h01]
    linear_combination hsc

/-- `K`-similarity invariance of the FSCc matrix of any `K`-orbit cycle (Example 3.1(2),
`parabolic1.tex:1874,1908`). -/
theorem sl2ToClifford_conj_kOrbitCycle_subgroupK (σ_c s σ t ϕ : ℝ) :
    sl2ToClifford σ_c (subgroupK ϕ) * fscMatrix σ_c s (kOrbitCycle σ t) *
        sl2ToClifford σ_c (subgroupK ϕ)⁻¹ =
      fscMatrix σ_c s (kOrbitCycle σ t) := by
  rw [sl2ToClifford_conj_fscMatrix, transformCycleCoeffs_kOrbitCycle_subgroupK]

/-- Projective intertwining on `ProjCycle K` (Corollary 3.1, Eq. (3.3),
Lemma 2.7, `parabolic1.tex:1980,1815,1679`): for every `[c] ∈ ℙ³(K)` and
`g ∈ SL(2, K)`, `projCycleAct g` intertwines the Möbius action on `projCycleLocus σ` and matrix
conjugation `g · C^s_{σ̆} · g⁻¹` on `M₂(Cl(σ̆))`. -/
theorem projCycleAct_intertwines {K : Type*} [Field K] (σ σ_c s : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (c : CycleCoeffs K) (hc : c ≠ 0) :
    (∀ p : K × K, cliffNormSq (moebiusDenom σ g p) ≠ 0 →
      (p ∈ projCycleLocus σ (Projectivization.mk K c hc) ↔
        moebiusAct σ g p ∈ projCycleLocus σ (projCycleAct g (Projectivization.mk K c hc)))) ∧
    fscMatrix σ_c s (transformCycleCoeffs c g) =
      sl2ToClifford σ_c g * fscMatrix σ_c s c * sl2ToClifford σ_c g⁻¹ := by
  refine ⟨fun p hden => ?_, (sl2ToClifford_conj_fscMatrix σ_c s c g).symm⟩
  rw [projCycleAct_mk, mem_projCycleLocus_iff_mk, mem_projCycleLocus_iff_mk,
    ← cycleQuadric_transformCycleCoeffs σ c g p hden, mul_eq_zero]
  simp only [hden, false_or]

/-- Kirillov's matrix realization `[[m, l e₀ + s n e₁], [-(l e₀ + s n e₁), k]]` of a cycle
(Remark 3.3, Eq. (3.10), `parabolic1.tex:1987,1994`). -/
def kirillovMatrix {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    Matrix (Fin 2) (Fin 2) (EPHClifford R σ_c) :=
  !![algebraMap R (EPHClifford R σ_c) c.m, c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c;
     -(c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c), algebraMap R (EPHClifford R σ_c) c.k]

theorem kirillovMatrix_def {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    kirillovMatrix σ_c s c =
      !![algebraMap R (EPHClifford R σ_c) c.m, c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c;
         -(c.l • e₀ R σ_c + (s * c.n) • e₁ R σ_c), algebraMap R (EPHClifford R σ_c) c.k] := by rfl

/-- Clifford determinant `det(C^s_{σ̆}) = l² - σ̆ s² n² - m k` of a cycle matrix
(Eq. (3.13), `parabolic1.tex:2044`). -/
def cycleDet {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) : R :=
  c.l ^ 2 - σ_c * s ^ 2 * c.n ^ 2 - c.m * c.k

theorem cycleDet_def {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    cycleDet σ_c s c = c.l ^ 2 - σ_c * s ^ 2 * c.n ^ 2 - c.m * c.k := by rfl

/-- Intertwining identity for `kirillovMatrix` (Remark 3.3, Eq. (3.10),
`parabolic1.tex:1987,1994`): multiplying `kirillovMatrix` on the right by `J = [[0, 1], [1, 0]]`
gives `fscMatrix`, and `(J * fscMatrix σ_c s c) * kirillovMatrix σ_c s c = (-det) • 1`. -/
theorem kirillovMatrix_intertwine_fscMatrix {R : Type*} [CommRing R] (σ_c s : R)
    (c : CycleCoeffs R) :
    let J : Matrix (Fin 2) (Fin 2) (EPHClifford R σ_c) := !![0, 1; 1, 0]
    kirillovMatrix σ_c s c * J = fscMatrix σ_c s c ∧
      (J * fscMatrix σ_c s c) * kirillovMatrix σ_c s c =
        (-cycleDet σ_c s c) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford R σ_c)) := by
  intro J
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [J, kirillovMatrix_def, fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      (apply ephClifford_ext <;>
        simp [J, kirillovMatrix_def, fscMatrix_def, cycleDet_def, Matrix.mul_apply,
          Fin.sum_univ_two, smul_eq_mul] <;>
        ring)

end FSCcRealization

/-! ### 4. First Invariants of Cycles, Focus, Zero-Radius Cycles, and Orthogonality (§3.2 & §4.1) -/

section CycleInvariantsAndOrthogonality

/-- Inner `σ̆`-product `⟨C^s_{σ̆}, C̃^s_{σ̆}⟩ = tr(C^s_{σ̆} C̃^s_{σ̆})` in `EPHClifford R σ_c`
(Definition 3.2, Eq. (3.11),
`parabolic1.tex:2017,2021`). -/
def cycleInner {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) : EPHClifford R σ_c :=
  Matrix.trace (fscMatrix σ_c s c * fscMatrix σ_c s c')

theorem cycleInner_def {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInner σ_c s c c' = Matrix.trace (fscMatrix σ_c s c * fscMatrix σ_c s c') := by rfl

/-- Explicit expansion of `cycleInner` into scalar and bivector `e₀₁` components (Definition 3.2,
Eq. (3.11), `parabolic1.tex:2017,2021`). -/
theorem cycleInner_eq {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInner σ_c s c c' =
      algebraMap R (EPHClifford R σ_c)
        (2 * σ_c * s ^ 2 * c.n * c'.n - 2 * c.l * c'.l + c.m * c'.k + c.k * c'.m) +
        (2 * s * (c.l * c'.n - c.n * c'.l)) • e₀₁ R σ_c := by
  apply ephClifford_ext <;>
    simp only [cycleInner_def, fscMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_neg, map_smul, cliffRe_mul,
      cliffE0_mul, cliffE1_mul, cliffE01_mul, cliffRe_algebraMap, cliffE0_algebraMap,
      cliffE1_algebraMap, cliffE01_algebraMap, cliffRe_e₀, cliffE0_e₀, cliffE1_e₀, cliffE01_e₀,
      cliffRe_e₁, cliffE0_e₁, cliffE1_e₁, cliffE01_e₁, cliffRe_e₀₁, cliffE0_e₀₁, cliffE1_e₀₁,
      cliffE01_e₀₁, smul_eq_mul] <;>
    ring

/-- Scalar part `Re ⟨C^s_{σ̆}, C̃^s_{σ̆}⟩` of the inner `σ̆`-product. -/
def cycleInnerRe {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) : R :=
  cliffRe (cycleInner σ_c s c c')

theorem cycleInnerRe_def {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInnerRe σ_c s c c' = cliffRe (cycleInner σ_c s c c') := by rfl

theorem cycleInnerRe_eq {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInnerRe σ_c s c c' =
      2 * σ_c * s ^ 2 * c.n * c'.n - 2 * c.l * c'.l + c.m * c'.k + c.k * c'.m := by
  rw [cycleInnerRe_def, cycleInner_eq]
  simp

theorem cycleInnerRe_comm {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInnerRe σ_c s c c' = cycleInnerRe σ_c s c' c := by
  simp only [cycleInnerRe_eq]
  ring

theorem cycleInner_add_symm {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    cycleInner σ_c s c c' + cycleInner σ_c s c' c =
      algebraMap R (EPHClifford R σ_c) (2 * cycleInnerRe σ_c s c c') := by
  rw [cycleInner_eq, cycleInner_eq, cycleInnerRe_eq]
  apply ephClifford_ext <;> simp <;> ring

/-- `SL(2, R)`-invariance of the real inner `σ̆`-product `cycleInnerRe`. -/
@[simp]
theorem cycleInnerRe_transformCycleCoeffs {R : Type*} [CommRing R] (σ_c s : R)
    (c c' : CycleCoeffs R) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    cycleInnerRe σ_c s (transformCycleCoeffs c g) (transformCycleCoeffs c' g) =
      cycleInnerRe σ_c s c c' := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  simp only [cycleInnerRe_eq, transformCycleCoeffs_k, transformCycleCoeffs_l,
    transformCycleCoeffs_n, transformCycleCoeffs_m]
  linear_combination
    (c.m * c'.k + c.k * c'.m - 2 * c.l * c'.l) *
      (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 + 1) * hdet

/-- Every FSCc matrix is traceless (`tr(C^s_{σ̆}) = 0`). -/
@[simp]
theorem trace_fscMatrix {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    Matrix.trace (fscMatrix σ_c s c) = 0 := by
  simp [fscMatrix_def, Matrix.trace, Fin.sum_univ_two]

/-- Fundamental Clifford Cayley–Hamilton identity `(C^s_{σ̆})² = -det(C^s_{σ̆}) I₂`. -/
theorem fscMatrix_mul_self {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    fscMatrix σ_c s c * fscMatrix σ_c s c =
      (-cycleDet σ_c s c) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford R σ_c)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (apply ephClifford_ext <;>
      simp [fscMatrix_def, cycleDet_def, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
      ring)

/-- Trace-determinant identity `⟨C^s_{σ̆}, C^s_{σ̆}⟩ = -2 det(C^s_{σ̆})` (Eq. (3.12),
Eq. (3.13), `parabolic1.tex:2035,2038`). -/
theorem cycleInner_self {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    cycleInner σ_c s c c = algebraMap R (EPHClifford R σ_c) (-2 * cycleDet σ_c s c) := by
  rw [cycleInner_eq, cycleDet_def]
  apply ephClifford_ext <;> simp <;> ring

@[simp]
theorem cycleInnerRe_self {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) :
    cycleInnerRe σ_c s c c = -2 * cycleDet σ_c s c := by
  rw [cycleInnerRe_def, cycleInner_self, cliffRe_algebraMap]

@[simp]
theorem cycleDet_smul {R : Type*} [CommRing R] (σ_c s r : R) (c : CycleCoeffs R) :
    cycleDet σ_c s (r • c) = r ^ 2 * cycleDet σ_c s c := by
  simp only [cycleDet_def, CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
    CycleCoeffs.smul_m, smul_eq_mul]
  ring

/-- `SL(2, R)`-invariance of `cycleDet` under `transformCycleCoeffs`. -/
@[simp]
theorem cycleDet_transformCycleCoeffs {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    cycleDet σ_c s (transformCycleCoeffs c g) = cycleDet σ_c s c := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  simp only [cycleDet_def, transformCycleCoeffs_k, transformCycleCoeffs_l,
    transformCycleCoeffs_n, transformCycleCoeffs_m]
  linear_combination
    (c.l ^ 2 - c.m * c.k) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 + 1) * hdet

/-- A cycle representative is `k`-normalized if `k = 1` (Definition 3.3,
`parabolic1.tex:2057`). -/
@[expose]
def IsKNormalized {R : Type*} [One R] (c : CycleCoeffs R) : Prop :=
  c.k = 1

/-- Scaling a cycle with `k ≠ 0` to its unique `k`-normalized representative `(1 / k) • c`. -/
@[expose]
def kNormalize {K : Type*} [Field K] (c : CycleCoeffs K) : CycleCoeffs K :=
  c.k⁻¹ • c

/-- Verification of `IsKNormalized` (Definition 3.3,
`parabolic1.tex:2057`). -/
theorem isKNormalized_kNormalize {K : Type*} [Field K] {c : CycleCoeffs K} (hk : c.k ≠ 0) :
    IsKNormalized (kNormalize c) := by
  simp [IsKNormalized, kNormalize, inv_mul_cancel₀ hk]

/-- A cycle representative is `det`-normalized if `det(C^s_{σ̆}) = 1` (Definition 3.3,
`parabolic1.tex:2057`). -/
@[expose]
def IsDetNormalized {R : Type*} [CommRing R] (σ_c s : R) (c : CycleCoeffs R) : Prop :=
  cycleDet σ_c s c = 1

/-- `SL(2, R)`-invariance of `det`-normalization (Definition 3.3,
`parabolic1.tex:2057`). -/
theorem isDetNormalized_transformCycleCoeffs {R : Type*} [CommRing R] (σ_c s : R)
    (c : CycleCoeffs R) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsDetNormalized σ_c s (transformCycleCoeffs c g) ↔ IsDetNormalized σ_c s c := by
  simp [IsDetNormalized]

/-- `σ̊`-focus `f_{σ̊}(c) = (l/k, (m k - l² + σ̊ n²) / (2 n k))` of a cycle (Definition 3.4, Eq.
(3.14), `parabolic1.tex:2076,2079`). -/
def cycleFocus {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) : K × K :=
  (c.l / c.k, (c.m * c.k - c.l ^ 2 + σ_r * c.n ^ 2) / (2 * c.n * c.k))

theorem cycleFocus_def {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    cycleFocus σ_r c =
      (c.l / c.k, (c.m * c.k - c.l ^ 2 + σ_r * c.n ^ 2) / (2 * c.n * c.k)) := by rfl

@[simp]
theorem cycleFocus_fst {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    (cycleFocus σ_r c).1 = c.l / c.k := by rfl

@[simp]
theorem cycleFocus_snd {K : Type*} [Field K] (σ_r : K) (c : CycleCoeffs K) :
    (cycleFocus σ_r c).2 = (c.m * c.k - c.l ^ 2 + σ_r * c.n ^ 2) / (2 * c.n * c.k) := by rfl

/-- Equivalence between the explicit `σ̊`-focus formula and the determinant formula
`(l/k, -det(C^s_{σ̊}) / (2 n k))` whenever `s² = 1` (Definition 3.4,
Eq. (3.14), `parabolic1.tex:2076,2079`). -/
theorem cycleFocus_eq_neg_cycleDet {K : Type*} [Field K] (σ_r : K) {s : K} (hs : s ^ 2 = 1)
    (c : CycleCoeffs K) :
    cycleFocus σ_r c = (c.l / c.k, -cycleDet σ_r s c / (2 * c.n * c.k)) := by
  ext
  · rfl
  · simp only [cycleFocus_snd, cycleDet_def, hs, mul_one]
    congr 1
    ring

theorem cycleFocus_smul {K : Type*} [Field K] (σ_r : K) {r : K} (hr : r ≠ 0)
    (c : CycleCoeffs K) :
    cycleFocus σ_r (r • c) = cycleFocus σ_r c := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  ext
  · simp [mul_div_mul_left _ _ hr]
  · simp only [cycleFocus_snd, CycleCoeffs.smul_m, CycleCoeffs.smul_k, CycleCoeffs.smul_l,
      CycleCoeffs.smul_n, smul_eq_mul]
    rw [show r * c.m * (r * c.k) - (r * c.l) ^ 2 + σ_r * (r * c.n) ^ 2 =
        r ^ 2 * (c.m * c.k - c.l ^ 2 + σ_r * c.n ^ 2) by ring,
      show 2 * (r * c.n) * (r * c.k) = r ^ 2 * (2 * c.n * c.k) by ring,
      mul_div_mul_left _ _ hr2]

/-- Focal length `n / (2 k)` of a cycle `c = (k, l, n, m)`. -/
def focalLength {K : Type*} [Field K] (c : CycleCoeffs K) : K :=
  c.n / (2 * c.k)

theorem focalLength_def {K : Type*} [Field K] (c : CycleCoeffs K) :
    focalLength c = c.n / (2 * c.k) := by rfl

theorem focalLength_smul {K : Type*} [Field K] {r : K} (hr : r ≠ 0) (c : CycleCoeffs K) :
    focalLength (r • c) = focalLength c := by
  simp only [focalLength_def, CycleCoeffs.smul_n, CycleCoeffs.smul_k, smul_eq_mul]
  rw [show 2 * (r * c.k) = r * (2 * c.k) by ring, mul_div_mul_left _ _ hr]

/-- Geometric meaning of the `h`-focus, `p`-focus, and `e`-focus for a parabola in `ℝ^p`
(Remark 3.4, `parabolic1.tex:2098`): `cycleFocus 1 c` is the geometric focus, `cycleFocus 0 c` is
the vertex on `cycleQuadric 0 c`, and `cycleFocus (-1) c` lies on the horizontal directrix. -/
theorem cycleFocus_parabola_geometry (c : CycleCoeffs ℝ) (hk : c.k ≠ 0) (hn : c.n ≠ 0) :
    cycleQuadric (0 : ℝ) c (cycleFocus (0 : ℝ) c) = 0 ∧
      cycleFocus (0 : ℝ) c =
        (((cycleFocus (1 : ℝ) c).1 + (cycleFocus (-1 : ℝ) c).1) / 2,
         ((cycleFocus (1 : ℝ) c).2 + (cycleFocus (-1 : ℝ) c).2) / 2) ∧
      (∀ p : ℝ × ℝ,
        cycleQuadric (0 : ℝ) c p = 0 ↔
          (p.1 - (cycleFocus (1 : ℝ) c).1) ^ 2 + (p.2 - (cycleFocus (1 : ℝ) c).2) ^ 2 =
            (p.2 - (cycleFocus (-1 : ℝ) c).2) ^ 2) := by
  refine ⟨?_, ?_, fun p => ?_⟩
  · simp only [cycleQuadric_def, cycleFocus_def]
    field_simp [hk, hn]
    ring
  · ext <;> simp only [cycleFocus_def] <;> field_simp [hk, hn] <;> ring
  · rw [cycleQuadric_parabolic_parabola c hk hn p]
    have hf1 : c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) + c.n / (2 * c.k) =
        (cycleFocus (1 : ℝ) c).2 := by
      simp only [cycleFocus_snd]
      field_simp [hk, hn]
    have hfm1 : c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) - c.n / (2 * c.k) =
        (cycleFocus (-1 : ℝ) c).2 := by
      simp only [cycleFocus_snd]
      field_simp [hk, hn]
      ring
    rw [hf1, hfm1, cycleFocus_fst]

/-- `σ`-zero-radius cycle `Z_σ(u, v) = (1, u, v, u² - σ v²)` centered at `(u, -σ_r v)`
(Definition 3.5, `parabolic1.tex:2114`). -/
def zeroRadiusCycle {R : Type*} [CommRing R] (σ : R) (p : R × R) : CycleCoeffs R :=
  ⟨1, p.1, p.2, p.1 ^ 2 - σ * p.2 ^ 2⟩

theorem zeroRadiusCycle_def {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    zeroRadiusCycle σ p = ⟨1, p.1, p.2, p.1 ^ 2 - σ * p.2 ^ 2⟩ := by rfl

@[simp] theorem zeroRadiusCycle_k {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    (zeroRadiusCycle σ p).k = 1 := by rfl
@[simp] theorem zeroRadiusCycle_l {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    (zeroRadiusCycle σ p).l = p.1 := by rfl
@[simp] theorem zeroRadiusCycle_n {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    (zeroRadiusCycle σ p).n = p.2 := by rfl
@[simp] theorem zeroRadiusCycle_m {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    (zeroRadiusCycle σ p).m = p.1 ^ 2 - σ * p.2 ^ 2 := by rfl

theorem zeroRadiusCycle_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (σ : R) (p : R × R) :
    zeroRadiusCycle σ p ≠ 0 := by
  intro h
  have hk := congrArg CycleCoeffs.k h
  simp at hk

@[simp]
theorem cycleDet_zeroRadiusCycle {R : Type*} [CommRing R] (σ : R) {s : R} (hs : s ^ 2 = 1)
    (p : R × R) :
    cycleDet σ s (zeroRadiusCycle σ p) = 0 := by
  simp only [cycleDet_def, zeroRadiusCycle_k, zeroRadiusCycle_l, zeroRadiusCycle_n,
    zeroRadiusCycle_m, hs]
  ring

@[simp]
theorem cycleCenter_zeroRadiusCycle {K : Type*} [Field K] (σ_r σ : K) (p : K × K) :
    cycleCenter σ_r (zeroRadiusCycle σ p) = (p.1, -σ_r * p.2) := by
  ext <;> simp [cycleCenter_def]

/-- Rank-one matrix factorization (Eq. (3.15), `parabolic1.tex:2123`)
`[[y, -y²], [1, -y]] = (1/2) [[y, y], [1, 1]] [[1, -y], [1, -y]]` of
`fscMatrix σ 1 (zeroRadiusCycle σ p)` for `y = planeVec K σ p`. -/
theorem fscMatrix_zeroRadiusCycle_factorization {K : Type*} [Field K] [NeZero (2 : K)]
    (σ : K) (p : K × K) :
    let y : EPHClifford K σ := planeVec K σ p
    fscMatrix σ 1 (zeroRadiusCycle σ p) = !![y, -y ^ 2; 1, -y] ∧
      (!![y, -y ^ 2; 1, -y] : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) =
        (2 : K)⁻¹ • (!![y, y; 1, 1] * !![1, -y; 1, -y]) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  intro y
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      (apply ephClifford_ext <;> simp [y, fscMatrix_def, planeVec_def, sq] <;> ring)
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      (apply ephClifford_ext <;> simp [y, sq, smul_eq_mul] <;> field_simp [h2] <;> ring)

/-- Geometric implementations of `σ_c`-zero-radius cycles (Definition 3.5, Remark 3.5,
`parabolic1.tex:2114,2169`):
1. `(σ = -1, σ_c = -1)`: the single point `{(u, v)}`;
2. `(σ = 1, σ_c = 1)`: the light cone `(x - u)² = (y + v)²`;
3. `(σ = 0)`: parabolas with focal length `v/2` and `σ_c`-focus on `{y = 0}`;
4. `(σ_c = 0)`: conic sections touching `{y = 0}` at `(u, 0)`. -/
theorem zeroRadiusCycle_implementations_geometry (u v : ℝ) (hv : v ≠ 0) :
    (∀ p : ℝ × ℝ,
      cycleQuadric (-1 : ℝ) (zeroRadiusCycle (-1 : ℝ) (u, v)) p = 0 ↔ p = (u, v)) ∧
    (∀ p : ℝ × ℝ,
      cycleQuadric (1 : ℝ) (zeroRadiusCycle (1 : ℝ) (u, v)) p = 0 ↔
        (p.1 - u) ^ 2 = (p.2 + v) ^ 2) ∧
    (∀ σ_c : ℝ,
      focalLength (zeroRadiusCycle σ_c (u, v)) = v / 2 ∧
      cycleFocus σ_c (zeroRadiusCycle σ_c (u, v)) = (u, 0)) ∧
    (cycleFocus (1 : ℝ) (zeroRadiusCycle (-1 : ℝ) (u, v)) = (u, v) ∧
      cycleFocus (-1 : ℝ) (zeroRadiusCycle (-1 : ℝ) (u, v)) = (u, 0)) ∧
    (cycleFocus (1 : ℝ) (zeroRadiusCycle (0 : ℝ) (u, v)) = (u, v / 2) ∧
      cycleFocus (0 : ℝ) (zeroRadiusCycle (0 : ℝ) (u, v)) = (u, 0)) ∧
    cycleFocus (1 : ℝ) (zeroRadiusCycle (1 : ℝ) (u, v)) = (u, 0) ∧
    (∀ σ x : ℝ, cycleQuadric σ (zeroRadiusCycle (0 : ℝ) (u, v)) (x, 0) = 0 ↔ x = u) := by
  refine ⟨fun p => ?_, fun p => ?_, fun σ_c => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun σ x => ?_⟩
  · have hq : cycleQuadric (-1 : ℝ) (zeroRadiusCycle (-1 : ℝ) (u, v)) p =
        (p.1 - u) ^ 2 + (p.2 - v) ^ 2 := by simp [cycleQuadric_def]; ring
    rw [hq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      sub_eq_zero, sub_eq_zero, Prod.ext_iff]
  · have hq : cycleQuadric (1 : ℝ) (zeroRadiusCycle (1 : ℝ) (u, v)) p =
        (p.1 - u) ^ 2 - (p.2 + v) ^ 2 := by simp [cycleQuadric_def]; ring
    rw [hq, sub_eq_zero]
  · refine ⟨by simp [focalLength_def], ?_⟩
    ext <;> simp [cycleFocus_def]
  · ext
    · simp [cycleFocus_def]
    · simp [cycleFocus_def]; field_simp [hv]; ring
  · ext <;> simp [cycleFocus_def]
  · ext
    · simp [cycleFocus_def]
    · simp [cycleFocus_def]; field_simp [hv]
  · ext <;> simp [cycleFocus_def]
  · ext <;> simp [cycleFocus_def]
  · have hq : cycleQuadric σ (zeroRadiusCycle (0 : ℝ) (u, v)) (x, 0) = (x - u) ^ 2 := by
      simp [cycleQuadric_def]; ring
    rw [hq, sq_eq_zero_iff, sub_eq_zero]

/-- Forward Möbius conjugation of a zero-radius cycle (Lemma 3.1,
`parabolic1.tex:2182`): for `g ∈ SL(2, K)` and `p ∈ K × K` with
`D = cliffNormSq (moebiusDenom σ g p) ≠ 0`,
`transformCycleCoeffs (zeroRadiusCycle σ p) g = D • zeroRadiusCycle σ (moebiusAct σ g p)`. -/
theorem transformCycleCoeffs_zeroRadiusCycle {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hden : cliffNormSq (moebiusDenom σ g p) ≠ 0) :
    transformCycleCoeffs (zeroRadiusCycle σ p) g =
      cliffNormSq (moebiusDenom σ g p) • zeroRadiusCycle σ (moebiusAct σ g p) := by
  set a := g.1 0 0
  set b := g.1 0 1
  set cc := g.1 1 0
  set d := g.1 1 1
  have hdet : a * d - b * cc = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  set D : K := (cc * p.1 + d) ^ 2 - σ * (cc * p.2) ^ 2
  have hD_eq : cliffNormSq (moebiusDenom σ g p) = D := by
    simp [cliffNormSq_moebiusDenom, D, cc, d]
  have hD_ne : D ≠ 0 := by rwa [← hD_eq]
  rw [hD_eq]
  ext
  · simp only [transformCycleCoeffs_k, zeroRadiusCycle_k, zeroRadiusCycle_l, zeroRadiusCycle_m,
      CycleCoeffs.smul_k, smul_eq_mul, D]
    ring
  · simp only [transformCycleCoeffs_l, zeroRadiusCycle_k, zeroRadiusCycle_l, zeroRadiusCycle_m,
      CycleCoeffs.smul_l, smul_eq_mul, moebiusAct_fst]
    change b * d * 1 + (a * d + b * cc) * p.1 + a * cc * (p.1 ^ 2 - σ * p.2 ^ 2) =
      D * (((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) / D)
    rw [mul_div_cancel₀ _ hD_ne]
    ring
  · simp only [transformCycleCoeffs_n, zeroRadiusCycle_n, CycleCoeffs.smul_n, smul_eq_mul,
      moebiusAct_snd]
    change p.2 = D * (p.2 / D)
    rw [mul_div_cancel₀ _ hD_ne]
  · simp only [transformCycleCoeffs_m, zeroRadiusCycle_k, zeroRadiusCycle_l, zeroRadiusCycle_m,
      CycleCoeffs.smul_m, smul_eq_mul, moebiusAct_fst, moebiusAct_snd]
    change b ^ 2 * 1 + 2 * a * b * p.1 + a ^ 2 * (p.1 ^ 2 - σ * p.2 ^ 2) =
      D * ((((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) / D) ^ 2 -
        σ * (p.2 / D) ^ 2)
    have had : a * (cc * p.1 + d) - cc * (a * p.1 + b) = 1 := by linear_combination hdet
    have hnum_id :
        ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 - σ * p.2 ^ 2 =
          ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2) * D := by
      calc
        ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 - σ * p.2 ^ 2 =
          ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 -
            σ * (a * (cc * p.1 + d) - cc * (a * p.1 + b)) ^ 2 * p.2 ^ 2 := by
          rw [had, one_pow, mul_one]
        _ = ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2) * D := by
          simp only [D]
          ring
    field_simp [hD_ne]
    linear_combination -hnum_id

/-- Matrix form of forward zero-radius cycle conjugation (Lemma 3.1,
`parabolic1.tex:2182`): `g Z^s_{σ̆}(p) g⁻¹ = D • Z^s_{σ̆}(g · p)` in `ℙ³(K)`. -/
theorem sl2ToClifford_conj_zeroRadiusCycle {K : Type*} [Field K] (σ σ_c s : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hden : cliffNormSq (moebiusDenom σ g p) ≠ 0) :
    sl2ToClifford σ_c g * fscMatrix σ_c s (zeroRadiusCycle σ p) * sl2ToClifford σ_c g⁻¹ =
      cliffNormSq (moebiusDenom σ g p) •
        fscMatrix σ_c s (zeroRadiusCycle σ (moebiusAct σ g p)) := by
  rw [sl2ToClifford_conj_fscMatrix, transformCycleCoeffs_zeroRadiusCycle σ g p hden,
    fscMatrix_smul]

/-- Counterexample witness for the inverse conjugation order `g⁻¹ Z g` versus `g Z g⁻¹`:
for `g = subgroupN 1` and `p = (0, 0)`, `g · p = (1, 0)`, whereas `g⁻¹ Z(p) g` gives
`Z((-1, 0)) = Z(g⁻¹ · p) ≠ λ • Z(g · p)` for every scalar `λ`. -/
theorem errata_lemma3_14_inv_conj_counterexample (σ σ_c : ℝ) :
    let g := subgroupN (1 : ℝ)
    let p : ℝ × ℝ := (0, 0)
    moebiusAct σ g p = (1, 0) ∧
      sl2ToClifford σ_c g⁻¹ * fscMatrix σ_c 1 (zeroRadiusCycle σ p) * sl2ToClifford σ_c g =
        fscMatrix σ_c 1 (zeroRadiusCycle σ (-1, 0)) ∧
      ∀ r : ℝ,
        sl2ToClifford σ_c g⁻¹ * fscMatrix σ_c 1 (zeroRadiusCycle σ p) * sl2ToClifford σ_c g ≠
          r • fscMatrix σ_c 1 (zeroRadiusCycle σ (moebiusAct σ g p)) := by
  intro g p
  have hg_inv : g⁻¹ = subgroupN (-1 : ℝ) := by
    rw [inv_eq_iff_mul_eq_one]
    simp [g]
  have hact : moebiusAct σ g p = (1, 0) := by simp [g, p]
  have hconj :
      sl2ToClifford σ_c g⁻¹ * fscMatrix σ_c 1 (zeroRadiusCycle σ p) * sl2ToClifford σ_c g =
        fscMatrix σ_c 1 (zeroRadiusCycle σ (-1, 0)) := by
    have h1 := sl2ToClifford_conj_zeroRadiusCycle σ σ_c 1 g⁻¹ p (by
      rw [hg_inv, cliffNormSq_moebiusDenom]
      have h10 : (subgroupN (-1 : ℝ)).1 1 0 = 0 := by rfl
      have h11 : (subgroupN (-1 : ℝ)).1 1 1 = 1 := by rfl
      simp [h10, h11])
    rw [inv_inv] at h1
    rw [h1, hg_inv]
    have hden1 : cliffNormSq (moebiusDenom σ (subgroupN (-1 : ℝ)) p) = 1 := by
      rw [cliffNormSq_moebiusDenom]
      have h10 : (subgroupN (-1 : ℝ)).1 1 0 = 0 := by rfl
      have h11 : (subgroupN (-1 : ℝ)).1 1 1 = 1 := by rfl
      simp [h10, h11]
    rw [hden1, one_smul, moebiusAct_subgroupN]
    simp [p]
  refine ⟨hact, hconj, fun r hr => ?_⟩
  rw [hconj, hact, ← fscMatrix_smul] at hr
  have hinj := fscMatrix_injective σ_c (one_ne_zero : (1 : ℝ) ≠ 0) hr
  have hk := congrArg CycleCoeffs.k hinj
  have hl := congrArg CycleCoeffs.l hinj
  simp at hk hl
  linarith

/-- Self-adjoint cycle predicate `c.n = 0` (Definition 3.6,
`parabolic1.tex:2195`). For `σ_c ≠ 0` and `s ≠ 0` over a field of characteristic `≠ 2`, this is
equivalent to `Re ⟨C^s_{σ̆}, R^s_{σ̆}⟩ = 0` (`isSelfAdjointCycle_iff_cycleInnerRe`). -/
def IsSelfAdjointCycle {R : Type*} [CommRing R] (c : CycleCoeffs R) : Prop :=
  c.n = 0

theorem isSelfAdjointCycle_def {R : Type*} [CommRing R] (c : CycleCoeffs R) :
    IsSelfAdjointCycle c ↔ c.n = 0 := by exact Iff.rfl

/-- Explicit coefficient characterization `n = 0` of self-adjoint cycles (Definition 3.6,
`parabolic1.tex:2195`). -/
theorem isSelfAdjointCycle_iff_n_eq_zero {R : Type*} [CommRing R] (c : CycleCoeffs R) :
    IsSelfAdjointCycle c ↔ c.n = 0 := by exact Iff.rfl

/-- Trace / inner-product characterization `Re ⟨C^s_{σ̆}, R^s_{σ̆}⟩ = 0` of `IsSelfAdjointCycle`
when `σ_c ≠ 0` and `s ≠ 0` over a field of characteristic `≠ 2` (Definition 3.6,
`parabolic1.tex:2195`). -/
theorem isSelfAdjointCycle_iff_cycleInnerRe {K : Type*} [Field K] [NeZero (2 : K)]
    {σ_c s : K} (hσ : σ_c ≠ 0) (hs : s ≠ 0) (c : CycleCoeffs K) :
    IsSelfAdjointCycle c ↔ cycleInnerRe σ_c s c (realLineCycle K) = 0 := by
  rw [isSelfAdjointCycle_def, cycleInnerRe_eq]
  simp only [realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m, mul_one,
    mul_zero, sub_zero, add_zero]
  have hcoef : 2 * σ_c * s ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NeZero.ne (2 : K)) hσ) (pow_ne_zero 2 hs)
  exact (mul_eq_zero_iff_left hcoef).symm

/-- Parabolic inner product with the real line vanishes identically for every cycle (`σ_c = 0`). -/
theorem cycleInnerRe_realLineCycle_zero_left {R : Type*} [CommRing R] (s : R) (c : CycleCoeffs R) :
    cycleInnerRe (0 : R) s c (realLineCycle R) = 0 := by
  simp [cycleInnerRe_eq]

/-- Neutral illustration of why Definition 3.6 (`parabolic1.tex:2195`) restricts the trace
characterization `Re ⟨C^s_{σ̆}, R^s_{σ̆}⟩ = 0` to `σ_c ≠ 0` while defining self-adjoint cycles in
all signatures by `n = 0`: at `σ_c = 0`, `c = ⟨1, 0, 1, 0⟩` satisfies
`cycleInnerRe 0 1 c (realLineCycle ℝ) = 0` while `¬ IsSelfAdjointCycle c`. -/
theorem def3_6_parabolic_trace_degeneracy :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    cycleInnerRe (0 : ℝ) 1 c (realLineCycle ℝ) = 0 ∧ ¬ IsSelfAdjointCycle c := by
  simp [isSelfAdjointCycle_def, cycleInnerRe_eq]

/-- `SL(2, R)`-invariance of the family of self-adjoint cycles (Lemma 3.2, `parabolic1.tex:2212`).
-/
theorem isSelfAdjointCycle_transformCycleCoeffs {R : Type*} [CommRing R]
    (c : CycleCoeffs R) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsSelfAdjointCycle (transformCycleCoeffs c g) ↔ IsSelfAdjointCycle c := by
  rw [isSelfAdjointCycle_def, isSelfAdjointCycle_def, transformCycleCoeffs_n]

/-- Orthogonality of cycles `c` and `c'` with respect to `σ_c`, defined by
`Re ⟨C^s_{σ̆}, C'^s_{σ̆}⟩ = 0` (Definition 4.1, Eq. (4.2), `parabolic1.tex:2283,2288`). -/
@[expose]
def IsCycleOrthogonal {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) : Prop :=
  cycleInnerRe σ_c s c c' = 0

theorem isCycleOrthogonal_def {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    IsCycleOrthogonal σ_c s c c' ↔ cycleInnerRe σ_c s c c' = 0 := by exact Iff.rfl

theorem isCycleOrthogonal_comm {R : Type*} [CommRing R] (σ_c s : R) (c c' : CycleCoeffs R) :
    IsCycleOrthogonal σ_c s c c' ↔ IsCycleOrthogonal σ_c s c' c := by
  rw [isCycleOrthogonal_def, isCycleOrthogonal_def, cycleInnerRe_comm]

/-- Equivalence of `Re ⟨C, C'⟩ = 0` and `⟨C, C'⟩ + ⟨C', C⟩ = 0` over any field of
characteristic `≠ 2`. -/
theorem isCycleOrthogonal_iff_add_cycleInner {K : Type*} [Field K] [NeZero (2 : K)]
    (σ_c s : K) (c c' : CycleCoeffs K) :
    IsCycleOrthogonal σ_c s c c' ↔ cycleInner σ_c s c c' + cycleInner σ_c s c' c = 0 := by
  rw [isCycleOrthogonal_def, cycleInner_add_symm]
  constructor
  · intro h
    rw [h, mul_zero, map_zero]
  · intro h
    have hre := congrArg cliffRe h
    simp only [cliffRe_algebraMap, map_zero] at hre
    exact mul_left_cancel₀ (NeZero.ne (2 : K)) (hre.trans (mul_zero 2).symm)

/-- `SL(2, R)`-invariance of `σ̆`-orthogonality (Definition 4.1, Eq. (4.2),
`parabolic1.tex:2283,2288`). -/
theorem isCycleOrthogonal_transformCycleCoeffs {R : Type*} [CommRing R] (σ_c s : R)
    (c c' : CycleCoeffs R) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsCycleOrthogonal σ_c s (transformCycleCoeffs c g) (transformCycleCoeffs c' g) ↔
      IsCycleOrthogonal σ_c s c c' := by
  rw [isCycleOrthogonal_def, isCycleOrthogonal_def, cycleInnerRe_transformCycleCoeffs]

/-- Explicit bilinear coefficient criterion `2 σ̆ n' n - 2 l' l + k' m + m' k = 0` for
`σ̆`-orthogonality when `s² = 1` (Lemma 4.2,
Eq. (4.3a), `parabolic1.tex:2313,2320`). -/
theorem isCycleOrthogonal_iff_coeffs {R : Type*} [CommRing R] (σ_c : R) {s : R} (hs : s ^ 2 = 1)
    (c c' : CycleCoeffs R) :
    IsCycleOrthogonal σ_c s c c' ↔
      2 * σ_c * c'.n * c.n - 2 * c'.l * c.l + c'.k * c.m + c'.m * c.k = 0 := by
  rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]
  constructor <;> intro h <;> linear_combination h

/-- Elliptic, parabolic, and hyperbolic specializations of the `σ̆`-orthogonality criterion
(Lemma 4.2, Eq. (4.3b),
Eq. (4.3c), Eq. (4.3d), `parabolic1.tex:2313,2327,2329,2331`). -/
theorem isCycleOrthogonal_eph_specializations {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 1)
    (c c' : CycleCoeffs R) :
    (IsCycleOrthogonal (-1 : R) s c c' ↔
      -2 * c'.n * c.n - 2 * c'.l * c.l + c'.k * c.m + c'.m * c.k = 0) ∧
    (IsCycleOrthogonal (0 : R) s c c' ↔
      -2 * c'.l * c.l + c'.k * c.m + c'.m * c.k = 0) ∧
    (IsCycleOrthogonal (1 : R) s c c' ↔
      2 * c'.n * c.n - 2 * c'.l * c.l + c'.k * c.m + c'.m * c.k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCycleOrthogonal_iff_coeffs (-1 : R) hs]
    constructor <;> intro h <;> linear_combination h
  · rw [isCycleOrthogonal_iff_coeffs (0 : R) hs]
    constructor <;> intro h <;> linear_combination h
  · rw [isCycleOrthogonal_iff_coeffs (1 : R) hs]
    constructor <;> intro h <;> linear_combination h

end CycleInvariantsAndOrthogonality

end Papers.arxiv_math_0512416
