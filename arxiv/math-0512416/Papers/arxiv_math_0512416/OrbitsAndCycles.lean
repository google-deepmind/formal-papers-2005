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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_math_0512416.SL2Moebius

/-!
# Orbits of `A`, `N`, `K`, Fix-Subgroups, and Derived Vector Fields

This module formalizes the section on orbits and cycle invariance of Vladimir V. Kisil's
*Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416`) under standard Lean
axioms:

1. **Orbits and derived vector fields of `A`, `N`, `K`**:
   - Actions of `subgroupN` (horizontal translation) and `subgroupA` (dilation by `α⁻²`) on
     `K × K`, with derived vector fields `(1, 0)` and `(2u, 2v)` (`hasDerivAt_moebiusAct_subgroupN`,
     `hasDerivAt_moebiusAct_subgroupA`).
   - Action of `subgroupK`: uniform orbit equation `(u² - σ v²) - 2 v ((t⁻¹ - σ t) / 2) + 1 = 0`
     for the `K`-orbit through `(0, t)`, vertex curvature (`kOrbit_curvature_at_vertex`), elliptic
     coaxal circles (`kOrbit_elliptic_circle_coaxal`), parabolic focus/directrix, hyperbolic
     asymptotes and focal distance (`kOrbit_hyperbolic_focus`), and derived vector field
     `(u² + σ v² + 1, 2 u v)` (`hasDerivAt_moebiusAct_subgroupK`).
   - Right-angle cone sections realizing elliptic (`z = 0`), parabolic (`y = ±z`), and
     hyperbolic (`y = 0`) `K`-orbits (`coneSection_kOrbit`).
2. **Fix-subgroups of `e₁`**:
   - Explicit identification of the stabilizer of `(0, 1)` in `SL(2, ℝ)` for `σ = -1, 0, 1`
     (`subgroupK` for `σ = -1`, `subgroupN'` conjugate to `N` for `σ = 0`, `subgroupA'` conjugate
     to `A` for `σ = 1`) with `fixSubgroupMat`, the extended flip element `subgroupA''Flip`
     swapping `(0, ±1)`, orbit equation `(u² - σ v²) - 2 l v - σ = 0`, derived vector field
     `(u² + σ(v² - 1), 2 u v)` (`hasDerivAt_moebiusAct_fixSubgroup`), and generation of
     `SL(2, ℝ)` (`mem_closure_axb_and_fix`).
3. **Cycles and their `SL(2, ℝ)`-invariance**:
   - Quadratic cycle equation `k(u² - σ v²) - 2 l u - 2 n v + m = 0`, its Clifford form
     `-k(u e₀ + v e₁)² - 2(l u + n v) + m = 0`, and `K w² + L w - w L + M = 0`.
   - Elliptic circle, parabolic parabola, and hyperbolic rectangular hyperbola characterizations,
     exact covariance `cliffNormSq (moebiusDenom σ g p) * Q(g·c, g·p) = Q(c, p)`
     (`cycleQuadric_transformCycleCoeffs`), and Möbius invariance (`moebiusAct_preserves_cycles`).

## Main declarations

- `Papers.arxiv_math_0512416.moebiusAct_subgroupN`,
  `Papers.arxiv_math_0512416.moebiusAct_subgroupA`,
  `Papers.arxiv_math_0512416.kOrbit_eq_of_moebiusAct`,
  `Papers.arxiv_math_0512416.kOrbit_curvature_at_vertex`,
  `Papers.arxiv_math_0512416.kOrbit_elliptic_circle_coaxal`,
  `Papers.arxiv_math_0512416.kOrbit_hyperbolic_focus`,
  `Papers.arxiv_math_0512416.coneSection_kOrbit`.
- `Papers.arxiv_math_0512416.fixSubgroupMat`,
  `Papers.arxiv_math_0512416.subgroupK_eq_fixSubgroupMat`,
  `Papers.arxiv_math_0512416.subgroupN'`,
  `Papers.arxiv_math_0512416.subgroupN'_eq_fixSubgroupMat`,
  `Papers.arxiv_math_0512416.subgroupA'`,
  `Papers.arxiv_math_0512416.subgroupA'_eq_fixSubgroupMat`,
  `Papers.arxiv_math_0512416.subgroupA''Flip`,
  `Papers.arxiv_math_0512416.moebiusAct_fixSubgroupMat_orbit`,
  `Papers.arxiv_math_0512416.moebiusAct_fixE1_iff`,
  `Papers.arxiv_math_0512416.moebiusAct_subgroupK_fixE1`,
  `Papers.arxiv_math_0512416.moebiusAct_subgroupN'_fix_vertical`,
  `Papers.arxiv_math_0512416.moebiusAct_subgroupA'_fixE1`,
  `Papers.arxiv_math_0512416.mem_closure_axb_and_fix`.
- `Papers.arxiv_math_0512416.CycleCoeffs`,
  `Papers.arxiv_math_0512416.cycleQuadric_iff_clifford`,
  `Papers.arxiv_math_0512416.cycleQuadric_iff_compl`,
  `Papers.arxiv_math_0512416.moebiusAct_preserves_cycles`.

## Source correspondence

- `parabolic1.tex`, §2.2–§2.3.

## Formalization notes

See `README.md#formalization-notes` for minor sign/coefficient discrepancies (the elliptic
cycle squared radius `(l² + n² - k m)/k²` vs `m - (l² + n²)/k`, the parabolic directrix ordinate
`(v - v⁻¹)/2` vs `v - v⁻¹/2`, and the `z²` sign in the `t = 1` cone specialization).
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Orbits and Derived Vector Fields of `A`, `N`, and `K` -/

section SubgroupsANAndK

private lemma subgroupA_entry_00 {R : Type*} [CommRing R] (α : Rˣ) :
    (subgroupA α).1 0 0 = ((α⁻¹ : Rˣ) : R) := by rfl

private lemma subgroupA_entry_01 {R : Type*} [CommRing R] (α : Rˣ) :
    (subgroupA α).1 0 1 = 0 := by rfl

private lemma subgroupA_entry_10 {R : Type*} [CommRing R] (α : Rˣ) :
    (subgroupA α).1 1 0 = 0 := by rfl

private lemma subgroupA_entry_11 {R : Type*} [CommRing R] (α : Rˣ) :
    (subgroupA α).1 1 1 = (α : R) := by rfl

private lemma subgroupN_entry_00 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN ν).1 0 0 = 1 := by rfl

private lemma subgroupN_entry_01 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN ν).1 0 1 = ν := by rfl

private lemma subgroupN_entry_10 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN ν).1 1 0 = 0 := by rfl

private lemma subgroupN_entry_11 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN ν).1 1 1 = 1 := by rfl

/-- Translation action of the subgroup `N` (Lemma 2.1,
`parabolic1.tex:1295`): `moebiusAct σ (subgroupN ν) (u, v) = (u + ν, v)`. -/
@[simp]
theorem moebiusAct_subgroupN {K : Type*} [Field K] (σ ν : K) (p : K × K) :
    moebiusAct σ (subgroupN ν) p = (p.1 + ν, p.2) := by
  ext
  · rw [moebiusAct_fst, subgroupN_entry_00, subgroupN_entry_01, subgroupN_entry_10,
      subgroupN_entry_11]
    ring
  · rw [moebiusAct_snd, subgroupN_entry_10, subgroupN_entry_11]
    ring

/-- Dilation action of the subgroup `A` (Lemma 2.1,
`parabolic1.tex:1295`): `moebiusAct σ (subgroupA α) (u, v) = (α⁻² u, α⁻² v)`. -/
@[simp]
theorem moebiusAct_subgroupA {K : Type*} [Field K] (σ : K) (α : Kˣ) (p : K × K) :
    moebiusAct σ (subgroupA α) p = (((α⁻¹ : Kˣ) : K) ^ 2 * p.1, ((α⁻¹ : Kˣ) : K) ^ 2 * p.2) := by
  have hα : (α : K) ≠ 0 := Units.ne_zero α
  have hinv : ((α⁻¹ : Kˣ) : K) = (α : K)⁻¹ := Units.val_inv_eq_inv_val α
  ext
  · rw [moebiusAct_fst, subgroupA_entry_00, subgroupA_entry_01, subgroupA_entry_10,
      subgroupA_entry_11, hinv]
    field_simp [hα]
    ring
  · rw [moebiusAct_snd, subgroupA_entry_10, subgroupA_entry_11, hinv]
    field_simp [hα]
    ring

theorem hasDerivAt_moebiusAct_subgroupN (σ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun ν => moebiusAct σ (subgroupN ν) p) (1, 0) 0 := by
  have h : (fun ν => moebiusAct σ (subgroupN ν) p) = fun ν => (p.1 + ν, p.2) := by
    funext ν
    exact moebiusAct_subgroupN σ ν p
  rw [h]
  exact ((hasDerivAt_id 0).const_add p.1).prodMk (hasDerivAt_const 0 p.2)

theorem hasDerivAt_moebiusAct_subgroupA (σ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt
      (fun a : ℝ =>
        (moebiusAct σ (subgroupA ⟨Real.exp (-a), Real.exp a,
          by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero],
          by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩) p))
      (2 * p.1, 2 * p.2) 0 := by
  have hfun :
      (fun a : ℝ =>
        (moebiusAct σ (subgroupA ⟨Real.exp (-a), Real.exp a,
          by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero],
          by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩) p)) =
        fun a : ℝ => (Real.exp (2 * a) * p.1, Real.exp (2 * a) * p.2) := by
    funext a
    rw [moebiusAct_subgroupA]
    have hsq : Real.exp a ^ 2 = Real.exp (2 * a) := by
      rw [sq, ← Real.exp_add, two_mul]
    ext <;> simp [hsq]
  rw [hfun]
  have hd : HasDerivAt (fun a : ℝ => Real.exp (2 * a)) 2 0 := by
    have h2 : HasDerivAt (fun a : ℝ => 2 * a) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    simpa [Real.exp_zero] using h2.exp
  exact (hd.mul_const p.1).prodMk (hd.mul_const p.2)

theorem moebiusAct_subgroupK_denom (σ ϕ : ℝ) (p : ℝ × ℝ) :
    cliffNormSq (moebiusDenom σ (subgroupK ϕ) p) =
      (-Real.sin ϕ * p.1 + Real.cos ϕ) ^ 2 - σ * (-Real.sin ϕ * p.2) ^ 2 := by
  rw [cliffNormSq_moebiusDenom, subgroupK_entry_10, subgroupK_entry_11]

theorem moebiusAct_subgroupK_fst (σ ϕ : ℝ) (p : ℝ × ℝ) :
    (moebiusAct σ (subgroupK ϕ) p).1 =
      ((Real.cos ϕ * p.1 + Real.sin ϕ) * (-Real.sin ϕ * p.1 + Real.cos ϕ) -
        σ * Real.cos ϕ * (-Real.sin ϕ) * p.2 ^ 2) /
        ((-Real.sin ϕ * p.1 + Real.cos ϕ) ^ 2 - σ * (-Real.sin ϕ * p.2) ^ 2) := by
  rw [moebiusAct_fst, subgroupK_entry_00, subgroupK_entry_01, subgroupK_entry_10,
    subgroupK_entry_11]

theorem moebiusAct_subgroupK_snd (σ ϕ : ℝ) (p : ℝ × ℝ) :
    (moebiusAct σ (subgroupK ϕ) p).2 =
      p.2 / ((-Real.sin ϕ * p.1 + Real.cos ϕ) ^ 2 - σ * (-Real.sin ϕ * p.2) ^ 2) := by
  rw [moebiusAct_snd, subgroupK_entry_10, subgroupK_entry_11]

/-- Derived vector field of the `subgroupK` action (Lemma 2.3, `parabolic1.tex:1384,1391,1406`):
`(u² + σ v² + 1, 2 u v)`. -/
theorem hasDerivAt_moebiusAct_subgroupK (σ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun ϕ => moebiusAct σ (subgroupK ϕ) p)
      (p.1 ^ 2 + σ * p.2 ^ 2 + 1, 2 * p.1 * p.2) 0 := by
  set D : ℝ → ℝ := fun ϕ => (-Real.sin ϕ * p.1 + Real.cos ϕ) ^ 2 - σ * (-Real.sin ϕ * p.2) ^ 2
  set N₁ : ℝ → ℝ := fun ϕ =>
    (Real.cos ϕ * p.1 + Real.sin ϕ) * (-Real.sin ϕ * p.1 + Real.cos ϕ) -
      σ * Real.cos ϕ * (-Real.sin ϕ) * p.2 ^ 2
  have hD0 : D 0 = 1 := by simp [D]
  have hN₁0 : N₁ 0 = p.1 := by simp [N₁]
  have hD_deriv : HasDerivAt D (-2 * p.1) 0 := by
    have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have h1 : HasDerivAt (fun ϕ => -Real.sin ϕ * p.1 + Real.cos ϕ) (-p.1) 0 := by
      have h' : HasDerivAt (fun ϕ => (-p.1) * Real.sin ϕ + Real.cos ϕ) ((-p.1) * 1 + 0) 0 :=
        (hsin.const_mul (-p.1)).add hcos
      convert h' using 1
      · funext ϕ; ring
      · ring
    have h2 : HasDerivAt (fun ϕ => -Real.sin ϕ * p.2) (-p.2) 0 := by
      have h' : HasDerivAt (fun ϕ => (-p.2) * Real.sin ϕ) ((-p.2) * 1) 0 :=
        hsin.const_mul (-p.2)
      convert h' using 1
      · funext ϕ; ring
      · ring
    have h1sq : HasDerivAt (fun ϕ => (-Real.sin ϕ * p.1 + Real.cos ϕ) ^ 2) (2 * 1 * (-p.1)) 0 := by
      have hp := h1.pow 2
      convert hp using 1
      simp
    have h2sq : HasDerivAt (fun ϕ => σ * (-Real.sin ϕ * p.2) ^ 2) (σ * (2 * 0 * (-p.2))) 0 := by
      have hp := (h2.pow 2).const_mul σ
      convert hp using 1
      simp
    have hsub : HasDerivAt D (2 * 1 * (-p.1) - σ * (2 * 0 * (-p.2))) 0 := by
      convert h1sq.sub h2sq using 1
    convert hsub using 1
    ring
  have hN₁_deriv : HasDerivAt N₁ (1 - p.1 ^ 2 + σ * p.2 ^ 2) 0 := by
    have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hA : HasDerivAt (fun ϕ => Real.cos ϕ * p.1 + Real.sin ϕ) 1 0 := by
      have h' : HasDerivAt (fun ϕ => p.1 * Real.cos ϕ + Real.sin ϕ) (p.1 * 0 + 1) 0 :=
        (hcos.const_mul p.1).add hsin
      convert h' using 1
      · funext ϕ; ring
      · ring
    have hB : HasDerivAt (fun ϕ => -Real.sin ϕ * p.1 + Real.cos ϕ) (-p.1) 0 := by
      have h' : HasDerivAt (fun ϕ => (-p.1) * Real.sin ϕ + Real.cos ϕ) ((-p.1) * 1 + 0) 0 :=
        (hsin.const_mul (-p.1)).add hcos
      convert h' using 1
      · funext ϕ; ring
      · ring
    have hAB : HasDerivAt (fun ϕ => (Real.cos ϕ * p.1 + Real.sin ϕ) *
        (-Real.sin ϕ * p.1 + Real.cos ϕ)) (1 * 1 + p.1 * (-p.1)) 0 := by
      have hm := hA.mul hB
      convert hm using 1
      simp
    have hC : HasDerivAt (fun ϕ => σ * Real.cos ϕ * (-Real.sin ϕ) * p.2 ^ 2)
        (-(σ * p.2 ^ 2)) 0 := by
      have hcs : HasDerivAt (fun ϕ => Real.cos ϕ * (-Real.sin ϕ)) (0 * 0 + 1 * (-1)) 0 := by
        have hm := hcos.mul hsin.neg
        convert hm using 1
        simp
      have hcs' : HasDerivAt (fun ϕ => σ * (Real.cos ϕ * (-Real.sin ϕ)) * p.2 ^ 2)
          (σ * (-1) * p.2 ^ 2) 0 := by
        have hm := (hcs.const_mul σ).mul_const (p.2 ^ 2)
        convert hm using 1
        ring
      convert hcs' using 1
      · funext ϕ; ring
      · ring
    have hsub : HasDerivAt N₁ ((1 * 1 + p.1 * (-p.1)) - (-(σ * p.2 ^ 2))) 0 := by
      convert hAB.sub hC using 1
    convert hsub using 1
    ring
  have hf : (fun ϕ => moebiusAct σ (subgroupK ϕ) p) = fun ϕ => (N₁ ϕ / D ϕ, p.2 / D ϕ) := by
    funext ϕ
    ext
    · exact moebiusAct_subgroupK_fst σ ϕ p
    · exact moebiusAct_subgroupK_snd σ ϕ p
  rw [hf]
  have hd1 : HasDerivAt (fun ϕ => N₁ ϕ / D ϕ) (p.1 ^ 2 + σ * p.2 ^ 2 + 1) 0 := by
    have hq := hN₁_deriv.div hD_deriv (by norm_num [hD0])
    convert hq using 1
    rw [hD0, hN₁0]
    ring
  have hd2 : HasDerivAt (fun ϕ => p.2 / D ϕ) (2 * p.1 * p.2) 0 := by
    have hq := (hasDerivAt_const 0 p.2).div hD_deriv (by norm_num [hD0])
    convert hq using 1
    rw [hD0]
    ring
  exact hd1.prodMk hd2

/-- Equation of the `K`-orbit through `(0, t)` (Lemma 2.2,
Eq. (2.6), `parabolic1.tex:1356`):
`(u² - σ v²) - 2 v ((t⁻¹ - σ t)/2) + 1 = 0`. -/
theorem kOrbit_eq_of_moebiusAct {K : Type*} [Field K] (σ t : K) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0)
    (ϕ_c ϕ_s : K) (hunit : ϕ_c ^ 2 + ϕ_s ^ 2 = 1)
    (hden : (ϕ_c - ϕ_s * 0) ^ 2 - σ * (ϕ_s * t) ^ 2 ≠ 0) :
    let u := (ϕ_s * ϕ_c * (1 + σ * t ^ 2)) / (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2)
    let v := t / (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2)
    (u ^ 2 - σ * v ^ 2) - 2 * v * ((t⁻¹ - σ * t) / 2) + 1 = 0 := by
  have hD : ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  intro u v
  have h1 : ϕ_c ^ 2 = 1 - ϕ_s ^ 2 := by
    linear_combination hunit
  have hnum : ϕ_s ^ 2 * ϕ_c ^ 2 * (1 + σ * t ^ 2) ^ 2 - σ * t ^ 2 -
      (1 - σ * t ^ 2) * (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) +
      (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 = 0 := by
    rw [h1]
    ring
  have hpow : (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  calc
    (u ^ 2 - σ * v ^ 2) - 2 * v * ((t⁻¹ - σ * t) / 2) + 1 =
      (ϕ_s ^ 2 * ϕ_c ^ 2 * (1 + σ * t ^ 2) ^ 2 - σ * t ^ 2 -
          (1 - σ * t ^ 2) * (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) +
          (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2) /
        (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 := by
      simp only [u, v]
      rw [eq_div_iff hpow]
      have hsub1 : (ϕ_s * ϕ_c * (1 + σ * t ^ 2) / (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2)) ^ 2 *
          (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 =
          ϕ_s ^ 2 * ϕ_c ^ 2 * (1 + σ * t ^ 2) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ hpow]
        ring
      have hsub2 : (t / (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2)) ^ 2 *
          (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 = t ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ hpow]
      have hsub3 : 2 * (t / (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2)) * ((t⁻¹ - σ * t) / 2) *
          (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) ^ 2 =
          (1 - σ * t ^ 2) * (ϕ_c ^ 2 - σ * ϕ_s ^ 2 * t ^ 2) := by
        field_simp [ht, h2, hD]
      linear_combination hsub1 - σ * hsub2 - hsub3
    _ = 0 := by rw [hnum, zero_div]

/-- Real `K`-orbit theorem: for `p = moebiusAct σ (subgroupK ϕ) (0, t)` with nonzero denominator
and `t ≠ 0`, `p` satisfies the conic orbit equation `(u² - σ v²) - 2 v ((t⁻¹ - σ t)/2) + 1 = 0`. -/
theorem moebiusAct_subgroupK_orbit (σ ϕ t : ℝ) (ht : t ≠ 0)
    (hden : Real.cos ϕ ^ 2 - σ * Real.sin ϕ ^ 2 * t ^ 2 ≠ 0) :
    let p := moebiusAct σ (subgroupK ϕ) (0, t)
    (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * p.2 * ((t⁻¹ - σ * t) / 2) + 1 = 0 := by
  have hu : (moebiusAct σ (subgroupK ϕ) (0, t)).1 =
      (Real.sin ϕ * Real.cos ϕ * (1 + σ * t ^ 2)) /
        (Real.cos ϕ ^ 2 - σ * Real.sin ϕ ^ 2 * t ^ 2) := by
    rw [moebiusAct_subgroupK_fst]
    ring
  have hv : (moebiusAct σ (subgroupK ϕ) (0, t)).2 =
      t / (Real.cos ϕ ^ 2 - σ * Real.sin ϕ ^ 2 * t ^ 2) := by
    rw [moebiusAct_subgroupK_snd]
    ring
  dsimp only
  rw [hu, hv]
  exact kOrbit_eq_of_moebiusAct σ t ht two_ne_zero (Real.cos ϕ) (Real.sin ϕ)
    (Real.cos_sq_add_sin_sq ϕ) (by
      intro h0
      apply hden
      linear_combination h0)

/-- Calculus curvature of the `K`-orbit `γ(ϕ) = moebiusAct σ (subgroupK ϕ) (0, t)` at `ϕ = 0`
under `ht : t ≠ 0` and `hden : 1 + σ * t² ≠ 0`: `u'(0) = 1 + σ t²`, `v'(0) = 0`, `u''(0) = 0`,
`v''(0) = 2 t (1 + σ t²)`, so `v''(0)/u'(0)² = 2 t / (1 + σ t²)` and the signed Frenet curvature
equals `(sgn(1 + σ t²)) * 2 t / (1 + σ t²)`. -/
theorem kOrbit_curvature_at_vertex (σ t : ℝ) (ht : t ≠ 0) (hden : 1 + σ * t ^ 2 ≠ 0) :
    let u : ℝ → ℝ := fun ϕ => (moebiusAct σ (subgroupK ϕ) (0, t)).1
    let v : ℝ → ℝ := fun ϕ => (moebiusAct σ (subgroupK ϕ) (0, t)).2
    deriv u 0 = 1 + σ * t ^ 2 ∧ deriv v 0 = 0 ∧
      deriv (deriv u) 0 = 0 ∧ deriv (deriv v) 0 = 2 * t * (1 + σ * t ^ 2) ∧
      deriv (deriv v) 0 / (deriv u 0) ^ 2 = 2 * t / (1 + σ * t ^ 2) ∧
      (deriv u 0 * deriv (deriv v) 0 - deriv v 0 * deriv (deriv u) 0) /
          Real.sqrt (deriv u 0 ^ 2 + deriv v 0 ^ 2) ^ 3 =
        (if 0 < 1 + σ * t ^ 2 then 1 else -1) * (2 * t / (1 + σ * t ^ 2)) ∧
      (0 < 1 + σ * t ^ 2 →
        (deriv u 0 * deriv (deriv v) 0 - deriv v 0 * deriv (deriv u) 0) /
            Real.sqrt (deriv u 0 ^ 2 + deriv v 0 ^ 2) ^ 3 =
          2 * t / (1 + σ * t ^ 2)) ∧
      (σ * t + (t⁻¹ - σ * t) / 2)⁻¹ = 2 * t / (1 + σ * t ^ 2) := by
  intro u v
  set c : ℝ := 1 + σ * t ^ 2
  set D : ℝ → ℝ := fun ϕ => Real.cos ϕ ^ 2 - σ * Real.sin ϕ ^ 2 * t ^ 2
  set P : ℝ → ℝ := fun ϕ => Real.sin ϕ * Real.cos ϕ
  have hu_eq : u = fun ϕ => c * P ϕ / D ϕ := by
    funext ϕ; simp only [u, moebiusAct_subgroupK_fst, P, D, c]; ring
  have hv_eq : v = fun ϕ => t / D ϕ := by
    funext ϕ; simp only [v, moebiusAct_subgroupK_snd, D]; ring
  have hD0 : D 0 = 1 := by simp [D]
  have hP0 : P 0 = 0 := by simp [P]
  have hD_deriv : ∀ ϕ : ℝ, HasDerivAt D (-2 * c * P ϕ) ϕ := fun ϕ => by
    have h := ((Real.hasDerivAt_cos ϕ).pow 2).sub
      ((((Real.hasDerivAt_sin ϕ).pow 2).const_mul σ).mul_const (t ^ 2))
    convert h using 1; simp only [P, c]; ring
  have hP_deriv : ∀ ϕ : ℝ, HasDerivAt P (Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2) ϕ := fun ϕ => by
    have h := (Real.hasDerivAt_sin ϕ).mul (Real.hasDerivAt_cos ϕ)
    convert h using 1; ring
  set u1 : ℝ → ℝ := fun ϕ =>
    c * ((Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2) * D ϕ + 2 * c * P ϕ ^ 2) / D ϕ ^ 2
  set v1 : ℝ → ℝ := fun ϕ => (2 * c * t * P ϕ) / D ϕ ^ 2
  have hu1_at : ∀ ϕ : ℝ, D ϕ ≠ 0 → HasDerivAt u (u1 ϕ) ϕ := fun ϕ hDne => by
    rw [hu_eq]
    have hq := ((hP_deriv ϕ).const_mul c).div (hD_deriv ϕ) hDne
    convert hq using 1; simp only [u1]; ring
  have hv1_at : ∀ ϕ : ℝ, D ϕ ≠ 0 → HasDerivAt v (v1 ϕ) ϕ := fun ϕ hDne => by
    rw [hv_eq]
    have hq := (hasDerivAt_const ϕ t).div (hD_deriv ϕ) hDne
    convert hq using 1; simp only [v1]; ring
  have hdu0 : deriv u 0 = c := by
    simpa [u1, hD0, hP0] using (hu1_at 0 (by simp [hD0])).deriv
  have hdv0 : deriv v 0 = 0 := by
    simpa [v1, hD0, hP0] using (hv1_at 0 (by simp [hD0])).deriv
  have hnhd : {ϕ : ℝ | 0 < D ϕ} ∈ nhds (0 : ℝ) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous D)).mem_nhds (by simp [hD0])
  have hD0' : HasDerivAt D 0 0 := by simpa [hP0] using hD_deriv 0
  have hP0' : HasDerivAt P 1 0 := by simpa using hP_deriv 0
  have hD20' : HasDerivAt (fun ϕ => D ϕ ^ 2) 0 0 := by
    have h := hD0'.pow 2; convert h using 1; simp
  have hu2_at : HasDerivAt (deriv u) 0 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (by filter_upwards [hnhd] with ϕ hϕ; exact
      (hu1_at ϕ hϕ.ne').deriv)
    have hA0 : HasDerivAt (fun ϕ => Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2) 0 0 := by
      have h := ((Real.hasDerivAt_cos 0).pow 2).sub ((Real.hasDerivAt_sin 0).pow 2)
      convert h using 1; simp
    have hP20' : HasDerivAt (fun ϕ => P ϕ ^ 2) 0 0 := by
      have h := hP0'.pow 2; convert h using 1; simp [hP0]
    have hnum : HasDerivAt
        (fun ϕ => c * ((Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2) * D ϕ + 2 * c * P ϕ ^ 2)) 0 0 := by
      have h := ((hA0.mul hD0').add (hP20'.const_mul (2 * c))).const_mul c
      convert h using 1; simp [hD0]
    have hq := hnum.div hD20' (by simp [hD0])
    convert hq using 1; simp [hD0]
  have hv2_at : HasDerivAt (deriv v) (2 * t * c) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (by filter_upwards [hnhd] with ϕ hϕ; exact
      (hv1_at ϕ hϕ.ne').deriv)
    have hnum : HasDerivAt (fun ϕ => 2 * c * t * P ϕ) (2 * t * c) 0 := by
      have h := hP0'.const_mul (2 * c * t); convert h using 1; ring
    have hq := hnum.div hD20' (by simp [hD0])
    convert hq using 1; simp [hD0]
  have hdu2 : deriv (deriv u) 0 = 0 := hu2_at.deriv
  have hdv2 : deriv (deriv v) 0 = 2 * t * c := hv2_at.deriv
  have hκ1 : deriv (deriv v) 0 / (deriv u 0) ^ 2 = 2 * t / c := by
    rw [hdu0, hdv2]; field_simp [hden]
  have hκ2 : (deriv u 0 * deriv (deriv v) 0 - deriv v 0 * deriv (deriv u) 0) /
      Real.sqrt (deriv u 0 ^ 2 + deriv v 0 ^ 2) ^ 3 =
      (if 0 < c then 1 else -1) * (2 * t / c) := by
    rw [hdu0, hdv0, hdu2, hdv2, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs]
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul]; field_simp [hpos.ne']
    · push Not at hpos
      rw [abs_of_neg (lt_of_le_of_ne hpos hden)]; field_simp [hden]
  refine ⟨hdu0, hdv0, hdu2, hdv2, hκ1, hκ2, fun hpos => ?_, ?_⟩
  · simpa [c, hpos] using hκ2
  · have h1 : σ * t + (t⁻¹ - σ * t) / 2 = (1 + σ * t ^ 2) / (2 * t) := by
      field_simp [ht]; ring
    rw [h1, inv_div]

/-- Coaxal circle characterization (`σ = -1`, Lemma 2.3(e),
`parabolic1.tex:1373,1378`): the `K`-orbit through `(0, v)` is the circle
with center `(0, (v + v⁻¹)/2)` passing through `(0, v)` and `(0, v⁻¹)`. -/
theorem kOrbit_elliptic_circle (v x y : ℝ) (hv : v ≠ 0) :
    (x ^ 2 - (-1 : ℝ) * y ^ 2) - 2 * y * ((v⁻¹ - (-1 : ℝ) * v) / 2) + 1 = 0 ↔
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 = ((v - v⁻¹) / 2) ^ 2 := by
  have hdiff :
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 - ((v - v⁻¹) / 2) ^ 2 =
        (x ^ 2 - (-1 : ℝ) * y ^ 2) - 2 * y * ((v⁻¹ - (-1 : ℝ) * v) / 2) + 1 := by
    field_simp [hv]
    ring
  rw [← sub_eq_zero (b := ((v - v⁻¹) / 2) ^ 2), hdiff]

/-- Coaxal pencil property of elliptic `K`-orbits (`σ = -1`, Lemma 2.3,
Lemma 2.3(e)): for `v ≠ 0`, `x² + (y - (v + v⁻¹)/2)² = ((v - v⁻¹)/2)²` passes
through `(0, v)` and `(0, v⁻¹)`, and distinct circles (`v₁ ≠ v₂`, `v₁ * v₂ ≠ 1`) have radical axis
`{y = 0}`. -/
theorem kOrbit_elliptic_circle_coaxal :
    let P : ℝ → ℝ → ℝ → ℝ :=
      fun v x y => x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 - ((v - v⁻¹) / 2) ^ 2
    (∀ v : ℝ, v ≠ 0 →
      (0 : ℝ) ^ 2 + (v - (v + v⁻¹) / 2) ^ 2 = ((v - v⁻¹) / 2) ^ 2 ∧
      (0 : ℝ) ^ 2 + (v⁻¹ - (v + v⁻¹) / 2) ^ 2 = ((v - v⁻¹) / 2) ^ 2) ∧
    (∀ v₁ v₂ x y : ℝ, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ → v₁ * v₂ ≠ 1 →
      (P v₁ x y = P v₂ x y ↔ y = 0)) := by
  intro P
  refine ⟨fun v hv => ⟨by ring, by ring⟩, fun v₁ v₂ x y hv₁ hv₂ hne hprod => ?_⟩
  have hdiff : P v₁ x y - P v₂ x y =
      ((v₂ - v₁) * (v₁ * v₂ - 1) / (v₁ * v₂)) * y := by
    simp only [P]; field_simp [hv₁, hv₂]; ring
  have hcoef : (v₂ - v₁) * (v₁ * v₂ - 1) / (v₁ * v₂) ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hprod))
      (mul_ne_zero hv₁ hv₂)
  rw [← sub_eq_zero, hdiff, mul_eq_zero]
  simp [hcoef]

/-- Parabolic focus/directrix characterization (`σ = 0`, Lemma 2.3(p),
`parabolic1.tex:1388`): the `K`-orbit through `(0, v/2)` has vertex `(0, v/2)`, focus
`(0, (v + v⁻¹)/2)`, and horizontal directrix `y = (v - v⁻¹)/2`. -/
theorem kOrbit_parabolic_focus_directrix (v x y : ℝ) (hv : v ≠ 0) :
    (x ^ 2 - (0 : ℝ) * y ^ 2) - 2 * y * (((v / 2)⁻¹ - 0 * (v / 2)) / 2) + 1 = 0 ↔
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 = (y - (v - v⁻¹) / 2) ^ 2 := by
  have hdiff :
      x ^ 2 + (y - (v + v⁻¹) / 2) ^ 2 - (y - (v - v⁻¹) / 2) ^ 2 =
        (x ^ 2 - (0 : ℝ) * y ^ 2) - 2 * y * (((v / 2)⁻¹ - 0 * (v / 2)) / 2) + 1 := by
    field_simp [hv]
    ring
  rw [← sub_eq_zero (b := (y - (v - v⁻¹) / 2) ^ 2), hdiff]

/-- Hyperbolic asymptotes characterization (`σ = 1`, `v ≠ 0`, Lemma 2.3(h),
`parabolic1.tex:1402`): the `K`-orbit through `(0, v)` is the rectangular hyperbola
`x² - (y + (v⁻¹ - v)/2)² = -((v + v⁻¹)/2)²`, with semi-transverse axis `a = (v + v⁻¹)/2` and
focal distance `2 p = √2 * (v + v⁻¹)`. -/
theorem kOrbit_hyperbolic_canonical (v x y : ℝ) (hv : v ≠ 0) :
    (x ^ 2 - (1 : ℝ) * y ^ 2) - 2 * y * ((v⁻¹ - (1 : ℝ) * v) / 2) + 1 = 0 ↔
      x ^ 2 - (y + (v⁻¹ - v) / 2) ^ 2 = -((v + v⁻¹) / 2) ^ 2 := by
  have hdiff :
      x ^ 2 - (y + (v⁻¹ - v) / 2) ^ 2 - (-((v + v⁻¹) / 2) ^ 2) =
        (x ^ 2 - (1 : ℝ) * y ^ 2) - 2 * y * ((v⁻¹ - (1 : ℝ) * v) / 2) + 1 := by
    field_simp [hv]
    ring
  rw [← sub_eq_zero (b := -((v + v⁻¹) / 2) ^ 2), hdiff]

/-- Hyperbolic focal distance and upper focus (Lemma 2.3(h), `parabolic1.tex:1395–1404`):
for `v > 0`, letting `p = (v² + 1) / (√2 v)` and
`c = (v⁻¹ - v) / 2`, `p² = ((v + v⁻¹)/2)² * 2` and the upper focus height `-c + p` equals
`p - √(p²/2 - 1)` when `0 < v < 1` (`v⁻¹ > v`) and `p + √(p²/2 - 1)` when `v ≥ 1`. -/
theorem kOrbit_hyperbolic_focus (v : ℝ) (hv : 0 < v) :
    let p : ℝ := (v ^ 2 + 1) / (Real.sqrt 2 * v)
    let f : ℝ := if v < 1 then p - Real.sqrt (p ^ 2 / 2 - 1) else p + Real.sqrt (p ^ 2 / 2 - 1)
    0 ≤ p ^ 2 / 2 - 1 ∧
      f = -(v⁻¹ - v) / 2 + p ∧
      (2 * p) ^ 2 = 2 * (v + v⁻¹) ^ 2 := by
  intro p f
  have hrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : p ^ 2 / 2 - 1 = ((v⁻¹ - v) / 2) ^ 2 := by
    simp only [p]
    field_simp [hv.ne', hrt]
    rw [hsq2]
    ring
  have hnonneg : 0 ≤ p ^ 2 / 2 - 1 := by rw [hdiff]; positivity
  have hsqrt : Real.sqrt (p ^ 2 / 2 - 1) = |(v⁻¹ - v) / 2| := by
    rw [hdiff, Real.sqrt_sq_eq_abs]
  refine ⟨hnonneg, ?_, ?_⟩
  · simp only [f, hsqrt]
    split_ifs with hv1
    · have hpos : 0 < (v⁻¹ - v) / 2 := by
        have hlt : 1 < v⁻¹ := (one_lt_inv₀ hv).mpr hv1
        linarith
      rw [abs_of_pos hpos]
      ring
    · push Not at hv1
      have hnonpos : (v⁻¹ - v) / 2 ≤ 0 := by
        have hle : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
        linarith
      rw [abs_of_nonpos hnonpos]
      ring
  · simp only [p]
    field_simp [hv.ne', hrt]
    rw [hsq2]

/-- Cone section realization of `K`-orbits (Lemma 2.4, Eq. (2.7),
`parabolic1.tex:1428,1434`): the double-sided right-angle cone
`x² + (y - (t + t⁻¹)/2)² - (z - (t - t⁻¹)/2)² = 0` sliced by `z = 0`, `y = z`, and `y = 0`
gives the elliptic, parabolic, and hyperbolic `K`-orbits respectively. -/
theorem coneSection_kOrbit (t x y z : ℝ) (ht : t ≠ 0) :
    let coneEq := x ^ 2 + (y - (t + t⁻¹) / 2) ^ 2 - (z - (t - t⁻¹) / 2) ^ 2 = 0
    (z = 0 → (coneEq ↔
      (x ^ 2 - (-1 : ℝ) * y ^ 2) - 2 * y * ((t⁻¹ - (-1 : ℝ) * t) / 2) + 1 = 0)) ∧
    (y = z → (coneEq ↔
      (x ^ 2 - (0 : ℝ) * z ^ 2) - 2 * z * (((t / 2)⁻¹ - 0 * (t / 2)) / 2) + 1 = 0)) ∧
    (y = 0 → (coneEq ↔
      (x ^ 2 - (1 : ℝ) * z ^ 2) - 2 * z * ((t⁻¹ - (1 : ℝ) * t) / 2) + 1 = 0)) := by
  refine ⟨fun hz => ?_, fun hyz => ?_, fun hy => ?_⟩
  · subst hz
    have hdiff :
        x ^ 2 + (y - (t + t⁻¹) / 2) ^ 2 - (0 - (t - t⁻¹) / 2) ^ 2 =
          (x ^ 2 - (-1 : ℝ) * y ^ 2) - 2 * y * ((t⁻¹ - (-1 : ℝ) * t) / 2) + 1 := by
      field_simp [ht]
      ring
    rw [hdiff]
  · subst hyz
    have hdiff :
        x ^ 2 + (y - (t + t⁻¹) / 2) ^ 2 - (y - (t - t⁻¹) / 2) ^ 2 =
          (x ^ 2 - (0 : ℝ) * y ^ 2) - 2 * y * (((t / 2)⁻¹ - 0 * (t / 2)) / 2) + 1 := by
      field_simp [ht]
      ring
    rw [hdiff]
  · subst hy
    have hdiff :
        x ^ 2 + (0 - (t + t⁻¹) / 2) ^ 2 - (z - (t - t⁻¹) / 2) ^ 2 =
          (x ^ 2 - (1 : ℝ) * z ^ 2) - 2 * z * ((t⁻¹ - (1 : ℝ) * t) / 2) + 1 := by
      field_simp [ht]
      ring
    rw [hdiff]

end SubgroupsANAndK

/-! ### 2. Fix-Subgroups of `e₁` and Derived Vector Fields (§2.4) -/

section FixSubgroups

/-- Uniform `SL(2, R)` fix-subgroup matrix `[[a, -σ b], [-b, a]]` with `a² - σ b² = 1`
(Lemma 2.5, `parabolic1.tex:1487`). -/
@[expose] def fixSubgroupMat {R : Type*} [CommRing R] (σ a b : R) (hab : a ^ 2 - σ * b ^ 2 = 1) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![a, -(σ * b); -b, a], by
    rw [Matrix.det_fin_two_of]
    linear_combination hab⟩

theorem subgroupK_eq_fixSubgroupMat (ϕ : ℝ) :
    subgroupK ϕ = fixSubgroupMat (-1 : ℝ) (Real.cos ϕ) (Real.sin ϕ)
      (by linear_combination Real.cos_sq_add_sin_sq ϕ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fixSubgroupMat]

/-- Parabolic fix-subgroup `N'_p` element `[[1, 0], [-ν, 1]]` (Lemma 2.5(p),
Eq. (2.8), `parabolic1.tex:1497,1500`). -/
@[expose] def subgroupN' {R : Type*} [CommRing R] (ν : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; -ν, 1], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem subgroupN'_entry_00 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN' ν).1 0 0 = 1 := by rfl

@[simp] theorem subgroupN'_entry_01 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN' ν).1 0 1 = 0 := by rfl

@[simp] theorem subgroupN'_entry_10 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN' ν).1 1 0 = -ν := by rfl

@[simp] theorem subgroupN'_entry_11 {R : Type*} [CommRing R] (ν : R) :
    (subgroupN' ν).1 1 1 = 1 := by rfl

theorem subgroupN'_eq_fixSubgroupMat {R : Type*} [CommRing R] (ν : R) :
    subgroupN' ν = fixSubgroupMat (0 : R) 1 ν (by simp) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [subgroupN', fixSubgroupMat]

/-- Weyl reflection element `J = [[0, 1], [-1, 0]] ∈ SL(2, R)` conjugating `subgroupN` and
`subgroupN'`. -/
def weylJ {R : Type*} [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem weylJ_entry_00 {R : Type*} [CommRing R] : (weylJ (R := R)).1 0 0 = 0 := by rfl
@[simp] theorem weylJ_entry_01 {R : Type*} [CommRing R] : (weylJ (R := R)).1 0 1 = 1 := by rfl
@[simp] theorem weylJ_entry_10 {R : Type*} [CommRing R] : (weylJ (R := R)).1 1 0 = -1 := by rfl
@[simp] theorem weylJ_entry_11 {R : Type*} [CommRing R] : (weylJ (R := R)).1 1 1 = 0 := by rfl

theorem weylJ_conj_subgroupN {R : Type*} [CommRing R] (ν : R) :
    weylJ * subgroupN ν * weylJ⁻¹ = subgroupN' ν := by
  let weylJInv : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  have hinv : (weylJ (R := R))⁻¹ = weylJInv := by
    rw [inv_eq_iff_mul_eq_one]; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weylJ, weylJInv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]; apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, weylJ, weylJInv, subgroupN',
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [subgroupN_entry_10, subgroupN_entry_11]; ring
  · rw [subgroupN_entry_00, subgroupN_entry_01, subgroupN_entry_10, subgroupN_entry_11]; ring
  · rw [subgroupN_entry_01, subgroupN_entry_11]; ring
  · rw [subgroupN_entry_00, subgroupN_entry_10]; ring

/-- Hyperbolic fix-subgroup `A'_h` element `[[cosh τ, -sinh τ], [-sinh τ, cosh τ]]`
(Lemma 2.5(h), Eq. (2.9), `parabolic1.tex:1506,1510`). -/
noncomputable def subgroupA' (τ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cosh τ, -Real.sinh τ; -Real.sinh τ, Real.cosh τ], by
    rw [Matrix.det_fin_two_of]
    nlinarith [Real.cosh_sq_sub_sinh_sq τ]⟩

@[simp] theorem subgroupA'_entry_00 (τ : ℝ) : (subgroupA' τ).1 0 0 = Real.cosh τ := by rfl
@[simp] theorem subgroupA'_entry_01 (τ : ℝ) : (subgroupA' τ).1 0 1 = -Real.sinh τ := by rfl
@[simp] theorem subgroupA'_entry_10 (τ : ℝ) : (subgroupA' τ).1 1 0 = -Real.sinh τ := by rfl
@[simp] theorem subgroupA'_entry_11 (τ : ℝ) : (subgroupA' τ).1 1 1 = Real.cosh τ := by rfl

theorem subgroupA'_eq_fixSubgroupMat (τ : ℝ) :
    subgroupA' τ = fixSubgroupMat (1 : ℝ) (Real.cosh τ) (Real.sinh τ)
      (by linear_combination Real.cosh_sq_sub_sinh_sq τ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [subgroupA', fixSubgroupMat]

/-- Cayley conjugation matrix `(1/√2) [[1, -1], [1, 1]] ∈ SL(2, ℝ)` diagonalizing `subgroupA'`
into `subgroupA`. -/
noncomputable def cayleyConjMat : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1 / Real.sqrt 2, -(1 / Real.sqrt 2); 1 / Real.sqrt 2, 1 / Real.sqrt 2], by
    rw [Matrix.det_fin_two_of]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [hsq]⟩

theorem cayleyConj_subgroupA (τ : ℝ) :
    cayleyConjMat *
        subgroupA ⟨Real.exp τ, Real.exp (-τ),
          by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero],
          by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]⟩ *
        cayleyConjMat⁻¹ =
      subgroupA' τ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    field_simp [hrt]; linarith [hsq]
  let cayleyInv : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![1 / Real.sqrt 2, 1 / Real.sqrt 2; -(1 / Real.sqrt 2), 1 / Real.sqrt 2], by
      rw [Matrix.det_fin_two_of]; field_simp [hrt]; linarith [hsq]⟩
  have hinv : cayleyConjMat⁻¹ = cayleyInv := by
    rw [inv_eq_iff_mul_eq_one]; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cayleyConjMat, cayleyInv, Matrix.mul_apply, Fin.sum_univ_two, hrt2]
  rw [hinv]; apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  have hcosh : (Real.exp (-τ) + Real.exp τ) / 2 = Real.cosh τ := by rw [Real.cosh_eq]; ring
  have hsinh : (Real.exp (-τ) - Real.exp τ) / 2 = -Real.sinh τ := by rw [Real.sinh_eq]; ring
  have hexpinv :
      ((({ val := Real.exp τ, inv := Real.exp (-τ),
            val_inv := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero],
            inv_val := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] } : ℝˣ)⁻¹ : ℝˣ) : ℝ) =
        Real.exp (-τ) := by rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cayleyConjMat, cayleyInv, subgroupA',
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
     rw [subgroupA_entry_00, subgroupA_entry_01, subgroupA_entry_10, subgroupA_entry_11, hexpinv];
     field_simp [hrt]; rw [hsq]; linarith [hcosh, hsinh])

/-- Orbit equation of `fixSubgroupMat σ a b hab` starting at `(u₀, v₀)` (`v₀ ≠ 0`, Lemma 2.5,
`parabolic1.tex:1487`): `(u² - σ v²) - 2 v l - σ = 0` where
`l = (u₀² - σ v₀² - σ)/(2 v₀)`. -/
theorem moebiusAct_fixSubgroupMat_orbit {K : Type*} [Field K] (σ a b u₀ v₀ : K)
    (hab : a ^ 2 - σ * b ^ 2 = 1) (hv₀ : v₀ ≠ 0) (h2 : (2 : K) ≠ 0)
    (hden : cliffNormSq (moebiusDenom σ (fixSubgroupMat σ a b hab) (u₀, v₀)) ≠ 0) :
    let p := moebiusAct σ (fixSubgroupMat σ a b hab) (u₀, v₀)
    let l := (u₀ ^ 2 - σ * v₀ ^ 2 - σ) / (2 * v₀)
    (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * p.2 * l - σ = 0 := by
  set g := fixSubgroupMat σ a b hab
  set D : K := (-b * u₀ + a) ^ 2 - σ * (-b * v₀) ^ 2
  have hD_eq : cliffNormSq (moebiusDenom σ g (u₀, v₀)) = D := by
    rw [cliffNormSq_moebiusDenom]; simp [g, fixSubgroupMat, D]
  have hD_ne : D ≠ 0 := by rwa [← hD_eq]
  set N : K := (a * u₀ - σ * b) * (-b * u₀ + a) - σ * a * (-b) * v₀ ^ 2
  have hu : (moebiusAct σ g (u₀, v₀)).1 = N / D := by
    rw [moebiusAct_fst]; simp [g, fixSubgroupMat, N, D, sub_eq_add_neg]
  have hv : (moebiusAct σ g (u₀, v₀)).2 = v₀ / D := by
    rw [moebiusAct_snd]; simp [g, fixSubgroupMat, D]
  have ha2 : a ^ 2 = 1 + σ * b ^ 2 := by linear_combination hab
  have ha3 : a ^ 3 = a * (1 + σ * b ^ 2) := by linear_combination a * hab
  have ha4 : a ^ 4 = (1 + σ * b ^ 2) ^ 2 := by
    linear_combination (a ^ 2 + 1 + σ * b ^ 2) * hab
  have hnum : N ^ 2 - σ * v₀ ^ 2 - (u₀ ^ 2 - σ * v₀ ^ 2 - σ) * D - σ * D ^ 2 = 0 := by
    simp only [N, D]; ring_nf; rw [ha4, ha3, ha2]; ring
  dsimp only; rw [hu, hv]; field_simp [hv₀, h2, hD_ne]; linear_combination hnum

/-- Vertical-axis specialization (`u₀ = 0, v₀ = t`) of `moebiusAct_fixSubgroupMat_orbit`
(Lemma 2.5, `parabolic1.tex:1487`), recovering
`l = -(σ t² + σ)/(2 t)`. -/
theorem moebiusAct_fixSubgroupMat_orbit_vertical {K : Type*} [Field K] (σ a b t : K)
    (hab : a ^ 2 - σ * b ^ 2 = 1) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0)
    (hden : cliffNormSq (moebiusDenom σ (fixSubgroupMat σ a b hab) (0, t)) ≠ 0) :
    let p := moebiusAct σ (fixSubgroupMat σ a b hab) (0, t)
    (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * p.2 * (-(σ * t ^ 2 + σ) / (2 * t)) - σ = 0 := by
  have hl : ((0 : K) ^ 2 - σ * t ^ 2 - σ) / (2 * t) = -(σ * t ^ 2 + σ) / (2 * t) := by ring
  rw [← hl]
  exact moebiusAct_fixSubgroupMat_orbit σ a b 0 t hab ht h2 hden

/-- Characterization of the fix-subgroup of `(0, 1)` (Lemma 2.5,
`parabolic1.tex:1487`): `g ∈ SL(2, ℝ)` fixes `(0, 1)` with nonsingular denominator iff
`g = fixSubgroupMat σ a b hab`. -/
theorem moebiusAct_fixE1_iff (σ : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (moebiusAct σ g (0, 1) = (0, 1) ∧
      cliffNormSq (moebiusDenom σ g (0, 1)) ≠ 0) ↔
      (∃ a b : ℝ, ∃ hab : a ^ 2 - σ * b ^ 2 = 1, g = fixSubgroupMat σ a b hab) := by
  set a := g.1 0 0; set b := g.1 0 1; set c := g.1 1 0; set d := g.1 1 1
  have hdet : a * d - b * c = 1 := by rw [← Matrix.det_fin_two g.1]; exact g.prop
  have hD_eq : cliffNormSq (moebiusDenom σ g (0, 1)) = d ^ 2 - σ * c ^ 2 := by
    simp [cliffNormSq_moebiusDenom]; ring
  have hfst : (moebiusAct σ g (0, 1)).1 = (b * d - σ * a * c) / (d ^ 2 - σ * c ^ 2) := by
    simp [moebiusAct_fst]; ring
  have hsnd : (moebiusAct σ g (0, 1)).2 = 1 / (d ^ 2 - σ * c ^ 2) := by
    simp [moebiusAct_snd]; ring
  constructor
  · rintro ⟨hfix, hden⟩
    have hD_ne : d ^ 2 - σ * c ^ 2 ≠ 0 := by rwa [← hD_eq]
    have hsnd_eq := congrArg Prod.snd hfix; rw [hsnd] at hsnd_eq
    have hD_one : d ^ 2 - σ * c ^ 2 = 1 := by field_simp [hD_ne] at hsnd_eq; linarith
    have hfst_eq := congrArg Prod.fst hfix; rw [hfst, hD_one, div_one] at hfst_eq
    have ha_eq : a = d := by
      have hid : a * (d ^ 2 - σ * c ^ 2) = d * (a * d - b * c) + c * (b * d - σ * a * c) := by
        ring
      rwa [hD_one, mul_one, hdet, mul_one, hfst_eq, mul_zero, add_zero] at hid
    have hb_eq : b = σ * c := by
      have hid : b * (d ^ 2 - σ * c ^ 2) =
          d * (b * d - σ * a * c) + σ * c * (a * d - b * c) := by ring
      rwa [hD_one, mul_one, hfst_eq, mul_zero, zero_add, hdet, mul_one] at hid
    have hab : d ^ 2 - σ * (-c) ^ 2 = 1 := by linarith [hD_one, show (-c) ^ 2 = c ^ 2 by ring]
    refine ⟨d, -c, hab, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fixSubgroupMat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact ha_eq
    · rw [show g.1 0 1 = b from rfl, hb_eq]; ring
    · change g.1 1 0 = - -c; rw [neg_neg]
    · rfl
  · rintro ⟨a', b', hab, rfl⟩
    have hden' : cliffNormSq (moebiusDenom σ (fixSubgroupMat σ a' b' hab) (0, 1)) = 1 := by
      rw [cliffNormSq_moebiusDenom]; simp [fixSubgroupMat]; linear_combination hab
    refine ⟨?_, by rw [hden']; exact one_ne_zero⟩
    ext
    · rw [moebiusAct_fst]
      simp only [fixSubgroupMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      rw [show -(σ * b') * a' - σ * a' * -b' * 1 ^ 2 = 0 by ring, zero_div]
    · rw [moebiusAct_snd]
      simp only [fixSubgroupMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      rw [show a' ^ 2 - σ * (-b' * 1) ^ 2 = a' ^ 2 - σ * b' ^ 2 by ring, hab, div_one]

/-- Elliptic fix-subgroup invariance (Lemma 2.5(e), `parabolic1.tex:1491`):
`subgroupK ϕ` fixes `(0, 1)` under `moebiusAct (-1)`. -/
theorem moebiusAct_subgroupK_fixE1 (ϕ : ℝ) :
    moebiusAct (-1 : ℝ) (subgroupK ϕ) (0, 1) = (0, 1) := by
  rw [subgroupK_eq_fixSubgroupMat ϕ]
  exact ((moebiusAct_fixE1_iff (-1 : ℝ) _).mpr ⟨_, _, _, rfl⟩).1

/-- Parabolic fix-subgroup invariance (Lemma 2.5(p), Eq. (2.8),
`parabolic1.tex:1497,1500`): `subgroupN' ν` fixes every point `(0, v)` with denominator norm `1`. -/
theorem moebiusAct_subgroupN'_fix_vertical {K : Type*} [Field K] (ν v : K) :
    cliffNormSq (moebiusDenom (0 : K) (subgroupN' ν) (0, v)) = 1 ∧
      moebiusAct (0 : K) (subgroupN' ν) (0, v) = (0, v) := by
  refine ⟨by simp [cliffNormSq_moebiusDenom], ?_⟩
  ext <;> simp [moebiusAct_fst, moebiusAct_snd]

/-- Hyperbolic fix-subgroup invariance (Lemma 2.5(h), Eq. (2.9),
`parabolic1.tex:1506,1510`): `subgroupA' τ` fixes `(0, 1)` under `moebiusAct 1`. -/
theorem moebiusAct_subgroupA'_fixE1 (τ : ℝ) :
    moebiusAct (1 : ℝ) (subgroupA' τ) (0, 1) = (0, 1) := by
  rw [subgroupA'_eq_fixSubgroupMat τ]
  exact ((moebiusAct_fixE1_iff (1 : ℝ) _).mpr ⟨_, _, _, rfl⟩).1

/-- Derived vector field of the normalized fix-subgroup
`t ↦ fixSubgroupMat σ (1/√(1 - σ t²)) (t/√(1 - σ t²))` at `t = 0`: `(u² + σ(v² - 1), 2 u v)`. -/
theorem hasDerivAt_moebiusAct_fixSubgroup (σ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt
      (fun t =>
        let den : ℝ := Real.sqrt (1 - σ * t ^ 2)
        if h : 0 < 1 - σ * t ^ 2 then
          moebiusAct σ (fixSubgroupMat σ (1 / den) (t / den) (by
            have hsq : den ^ 2 = 1 - σ * t ^ 2 := Real.sq_sqrt h.le
            have hne : den ≠ 0 := Real.sqrt_ne_zero'.mpr h
            calc
              (1 / den) ^ 2 - σ * (t / den) ^ 2 = (1 - σ * t ^ 2) / den ^ 2 := by
                field_simp [hne]
              _ = 1 := by rw [hsq, div_self (ne_of_gt h)])) p
        else p)
      (p.1 ^ 2 + σ * (p.2 ^ 2 - 1), 2 * p.1 * p.2) 0 := by
  set D : ℝ → ℝ := fun t => (-t * p.1 + 1) ^ 2 - σ * (-t * p.2) ^ 2
  set N₁ : ℝ → ℝ := fun t =>
    (p.1 - σ * t) * (-t * p.1 + 1) - σ * (-t) * p.2 ^ 2
  have heventually : ∀ᶠ t in nhds (0 : ℝ),
      (let den : ℝ := Real.sqrt (1 - σ * t ^ 2)
        if h : 0 < 1 - σ * t ^ 2 then
          moebiusAct σ (fixSubgroupMat σ (1 / den) (t / den) (by
            have hsq : den ^ 2 = 1 - σ * t ^ 2 := Real.sq_sqrt h.le
            have hne : den ≠ 0 := Real.sqrt_ne_zero'.mpr h
            calc
              (1 / den) ^ 2 - σ * (t / den) ^ 2 = (1 - σ * t ^ 2) / den ^ 2 := by
                field_simp [hne]
              _ = 1 := by rw [hsq, div_self (ne_of_gt h)])) p
        else p) =
      (N₁ t / D t, p.2 * (1 - σ * t ^ 2) / D t) := by
    have hcont : Continuous (fun t : ℝ => 1 - σ * t ^ 2) := by fun_prop
    have hopen : IsOpen {t : ℝ | 0 < 1 - σ * t ^ 2} := isOpen_lt continuous_const hcont
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 - σ * 0 ^ 2)] with t ht
    simp only [ht, ↓reduceDIte]
    set den : ℝ := Real.sqrt (1 - σ * t ^ 2)
    have hden_ne : den ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    have hsq : den ^ 2 = 1 - σ * t ^ 2 := Real.sq_sqrt ht.le
    ext
    · rw [moebiusAct_fst]
      simp only [fixSubgroupMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, N₁, D]
      calc
        ((1 / den * p.1 + -(σ * (t / den))) * (-(t / den) * p.1 + 1 / den) -
            σ * (1 / den) * -(t / den) * p.2 ^ 2) /
            ((-(t / den) * p.1 + 1 / den) ^ 2 - σ * (-(t / den) * p.2) ^ 2) =
          (den ^ 2)⁻¹ * N₁ t / ((den ^ 2)⁻¹ * D t) := by
          simp only [N₁, D]; field_simp [hden_ne]; ring
        _ = N₁ t / D t := by
          rw [mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hden_ne))]
    · rw [moebiusAct_snd]
      simp only [fixSubgroupMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, D]
      calc
        p.2 / ((-(t / den) * p.1 + 1 / den) ^ 2 - σ * (-(t / den) * p.2) ^ 2) =
          (den ^ 2)⁻¹ * (p.2 * den ^ 2) / ((den ^ 2)⁻¹ * D t) := by
          simp only [D]; field_simp [hden_ne]
        _ = p.2 * (1 - σ * t ^ 2) / D t := by
          rw [mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hden_ne)), hsq]
  have hD0 : D 0 = 1 := by simp [D]
  have hN₁0 : N₁ 0 = p.1 := by simp [N₁]
  have hD_deriv : HasDerivAt D (-2 * p.1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * p.1 + 1) (-p.1) 0 := by
      have h' : HasDerivAt (fun t : ℝ => (-p.1) * t + 1) (-p.1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-p.1)).add_const 1
      convert h' using 1; funext t; ring
    have h2 : HasDerivAt (fun t : ℝ => -t * p.2) (-p.2) 0 := by
      have h' : HasDerivAt (fun t : ℝ => (-p.2) * t) (-p.2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-p.2)
      convert h' using 1; funext t; ring
    have h1sq : HasDerivAt (fun t : ℝ => (-t * p.1 + 1) ^ 2) (2 * 1 * (-p.1)) 0 := by
      have hp := h1.pow 2
      convert hp using 1; simp
    have h2sq : HasDerivAt (fun t : ℝ => σ * (-t * p.2) ^ 2) (σ * (2 * 0 * (-p.2))) 0 := by
      have hp := (h2.pow 2).const_mul σ
      convert hp using 1; simp
    have hsub : HasDerivAt D (2 * 1 * (-p.1) - σ * (2 * 0 * (-p.2))) 0 := by
      convert h1sq.sub h2sq using 1
    convert hsub using 1
    ring
  have hN₁_deriv : HasDerivAt N₁ (-(p.1 ^ 2) - σ + σ * p.2 ^ 2) 0 := by
    have hA : HasDerivAt (fun t : ℝ => p.1 - σ * t) (-σ) 0 := by
      have h' : HasDerivAt (fun t : ℝ => p.1 - σ * t) (0 - σ * 1) 0 :=
        (hasDerivAt_const 0 p.1).sub ((hasDerivAt_id (0 : ℝ)).const_mul σ)
      convert h' using 1
      ring
    have hB : HasDerivAt (fun t : ℝ => -t * p.1 + 1) (-p.1) 0 := by
      have h' : HasDerivAt (fun t : ℝ => (-p.1) * t + 1) (-p.1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-p.1)).add_const 1
      convert h' using 1; funext t; ring
    have hAB : HasDerivAt (fun t : ℝ => (p.1 - σ * t) * (-t * p.1 + 1))
        (-σ * 1 + p.1 * (-p.1)) 0 := by
      have hm := hA.mul hB
      convert hm using 1; simp
    have hC : HasDerivAt (fun t : ℝ => σ * (-t) * p.2 ^ 2) (-(σ * p.2 ^ 2)) 0 := by
      have h' : HasDerivAt (fun t : ℝ => (-(σ * p.2 ^ 2)) * t) (-(σ * p.2 ^ 2)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(σ * p.2 ^ 2))
      convert h' using 1; funext t; ring
    have hsub : HasDerivAt N₁ ((-σ * 1 + p.1 * (-p.1)) - (-(σ * p.2 ^ 2))) 0 := by
      convert hAB.sub hC using 1
    convert hsub using 1
    ring
  have hnum2_deriv : HasDerivAt (fun t : ℝ => p.2 * (1 - σ * t ^ 2)) 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      have hp := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
      convert hp using 1
      · funext t; change t ^ 2 = t * t; ring
      · simp
    have hsub : HasDerivAt (fun t : ℝ => p.2 * (1 - σ * t ^ 2)) (p.2 * (0 - σ * 0)) 0 := by
      have hc := ((hasDerivAt_const 0 1).sub (hsq.const_mul σ)).const_mul p.2
      convert hc using 1
    convert hsub using 1
    ring
  have hd1 : HasDerivAt (fun t => N₁ t / D t) (p.1 ^ 2 + σ * (p.2 ^ 2 - 1)) 0 := by
    have hq := hN₁_deriv.div hD_deriv (by norm_num [hD0])
    convert hq using 1
    rw [hD0, hN₁0]
    ring
  have hd2 : HasDerivAt (fun t => p.2 * (1 - σ * t ^ 2) / D t) (2 * p.1 * p.2) 0 := by
    have hq := hnum2_deriv.div hD_deriv (by norm_num [hD0])
    convert hq using 1
    rw [hD0]
    ring
  exact HasDerivAt.congr_of_eventuallyEq (hd1.prodMk hd2) heventually

/-- In the hyperbolic case `σ = 1`, `g_flip = [[0, 1], [-1, 0]]` flips `(0, 1)` and `(0, -1)`. -/
def subgroupA''Flip : Matrix.SpecialLinearGroup (Fin 2) ℝ := weylJ

@[simp]
theorem moebiusAct_hyperbolic_flip :
    moebiusAct (1 : ℝ) subgroupA''Flip (0, 1) = (0, -1) ∧
      moebiusAct (1 : ℝ) subgroupA''Flip (0, -1) = (0, 1) := by
  constructor <;> ext <;>
    (try rw [moebiusAct_fst]) <;> (try rw [moebiusAct_snd]) <;>
    simp [subgroupA''Flip, weylJ]

/-- On the open orbit where `moebiusDenom σ g (0, 1)` has nonzero norm (`d² - σ c² ≠ 0`, and
in the hyperbolic case `d² - c² > 0` or `< 0`), every `g ∈ SL(2, ℝ)` factors as
`subgroupA α * subgroupN ν * h` with `h` fixing `(0, 1)` (or sending `(0, 1)` to `(0, -1)` when
`σ = 1` and `d² - c² < 0`). -/
theorem sl2_factor_axb_fix (σ : ℝ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hden : cliffNormSq (moebiusDenom σ g (0, 1)) ≠ 0) :
    ∃ (α : ℝˣ) (ν : ℝ) (h : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      g = subgroupA α * subgroupN ν * h ∧
      (moebiusAct σ h (0, 1) = (0, 1) ∨
        (σ = 1 ∧ moebiusAct σ h (0, 1) = (0, -1))) := by
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have hD_eq : cliffNormSq (moebiusDenom σ g (0, 1)) = d ^ 2 - σ * c ^ 2 := by
    rw [cliffNormSq_moebiusDenom]
    ring
  set D : ℝ := d ^ 2 - σ * c ^ 2
  have hD_ne : D ≠ 0 := by rwa [← hD_eq]
  set u := (b * d - σ * a * c) / D
  set v := 1 / D
  have hp_eq : moebiusAct σ g (0, 1) = (u, v) := by
    ext
    · rw [moebiusAct_fst]; ring
    · rw [moebiusAct_snd]; ring
  rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
  · have hσ1 : σ = 1 := by
      rcases hσ with rfl | rfl | rfl
      · exfalso; linarith [sq_nonneg d, sq_nonneg c]
      · exfalso; linarith [sq_nonneg d]
      · rfl
    subst hσ1
    have hpos : 0 < -D := by linarith
    set s : ℝ := Real.sqrt (-D)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = -D := Real.sq_sqrt hpos.le
    set α : ℝˣ := Units.mk0 s hs_pos.ne'
    set ν : ℝ := -(b * d - 1 * a * c)
    set h : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      (subgroupA α * subgroupN ν)⁻¹ * g
    refine ⟨α, ν, h, by rw [← mul_assoc, mul_inv_cancel, one_mul], Or.inr ⟨rfl, ?_⟩⟩
    have hden_N : cliffNormSq (moebiusDenom 1 (subgroupN ν) (0, -1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom, subgroupN_entry_10, subgroupN_entry_11]
      simp
    have hα_sq : ((α⁻¹ : ℝˣ) : ℝ) ^ 2 = (-D)⁻¹ := by
      calc
        ((α⁻¹ : ℝˣ) : ℝ) ^ 2 = (s ^ 2)⁻¹ := by simp [α, s]
        _ = (-D)⁻¹ := by rw [hs_sq]
    have hprod : moebiusAct 1 (subgroupA α * subgroupN ν) (0, -1) = (u, v) := by
      rw [← moebiusAct_mul 1 (subgroupA α) (subgroupN ν) (0, -1) hden_N]
      rw [moebiusAct_subgroupN, moebiusAct_subgroupA]
      ext
      · simp only [zero_add, hα_sq, ν, u]
        field_simp [hD_ne]
      · simp only [hα_sq, v]
        field_simp [hD_ne]
    have hden_AN : cliffNormSq (moebiusDenom 1 (subgroupA α * subgroupN ν) (0, -1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom]
      have h10 : (subgroupA α * subgroupN ν).1 1 0 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_10, subgroupA_entry_11, subgroupN_entry_00, subgroupN_entry_10]
        ring
      have h11 : (subgroupA α * subgroupN ν).1 1 1 = s := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_10, subgroupA_entry_11, subgroupN_entry_01, subgroupN_entry_11]
        change 0 * ν + (α : ℝ) * 1 = s
        simp [α]
      rw [h10, h11]
      simp [hs_pos.ne']
    rw [show h = (subgroupA α * subgroupN ν)⁻¹ * g from rfl,
      ← moebiusAct_mul 1 (subgroupA α * subgroupN ν)⁻¹ g (0, 1) hden, hp_eq, ← hprod,
      moebiusAct_mul 1 (subgroupA α * subgroupN ν)⁻¹ (subgroupA α * subgroupN ν) (0, -1) hden_AN]
    simp
  · set s : ℝ := Real.sqrt D
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
    have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
    set α : ℝˣ := Units.mk0 s hs_pos.ne'
    set ν : ℝ := b * d - σ * a * c
    set h : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      (subgroupA α * subgroupN ν)⁻¹ * g
    refine ⟨α, ν, h, by rw [← mul_assoc, mul_inv_cancel, one_mul], Or.inl ?_⟩
    have hden_N : cliffNormSq (moebiusDenom σ (subgroupN ν) (0, 1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom, subgroupN_entry_10, subgroupN_entry_11]
      simp
    have hα_sq : ((α⁻¹ : ℝˣ) : ℝ) ^ 2 = D⁻¹ := by
      calc
        ((α⁻¹ : ℝˣ) : ℝ) ^ 2 = (s ^ 2)⁻¹ := by simp [α, s]
        _ = D⁻¹ := by rw [hs_sq]
    have hprod : moebiusAct σ (subgroupA α * subgroupN ν) (0, 1) = (u, v) := by
      rw [← moebiusAct_mul σ (subgroupA α) (subgroupN ν) (0, 1) hden_N]
      rw [moebiusAct_subgroupN, moebiusAct_subgroupA]
      ext
      · simp only [zero_add, hα_sq, ν, u]
        rw [div_eq_mul_inv, mul_comm]
      · simp only [hα_sq, v]
        rw [one_div, mul_one]
    have hden_AN : cliffNormSq (moebiusDenom σ (subgroupA α * subgroupN ν) (0, 1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom]
      have h10 : (subgroupA α * subgroupN ν).1 1 0 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_10, subgroupA_entry_11, subgroupN_entry_00, subgroupN_entry_10]
        ring
      have h11 : (subgroupA α * subgroupN ν).1 1 1 = s := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_10, subgroupA_entry_11, subgroupN_entry_01, subgroupN_entry_11]
        change 0 * ν + (α : ℝ) * 1 = s
        simp [α]
      rw [h10, h11]
      simp [hs_pos.ne']
    rw [show h = (subgroupA α * subgroupN ν)⁻¹ * g from rfl,
      ← moebiusAct_mul σ (subgroupA α * subgroupN ν)⁻¹ g (0, 1) hden, hp_eq, ← hprod,
      moebiusAct_mul σ (subgroupA α * subgroupN ν)⁻¹ (subgroupA α * subgroupN ν) (0, 1) hden_AN]
    simp

/-- As a subgroup, `SL(2, ℝ)` is generated by `subgroupA`, `subgroupN`, and the fix-subgroup of
`(0, 1)` (with `subgroupA''Flip` in the hyperbolic case, Lemma 2.6): `g ∈ Subgroup.closure` for `σ ∈
{-1, 0, 1}`. -/
theorem mem_closure_axb_and_fix (σ : ℝ) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    g ∈ Subgroup.closure
      ({h | ∃ α : ℝˣ, h = subgroupA α} ∪
       {h | ∃ ν : ℝ, h = subgroupN ν} ∪
       {h | moebiusAct σ h (0, 1) = (0, 1) ∧
          cliffNormSq (moebiusDenom σ h (0, 1)) ≠ 0} ∪
       {h | σ = 1 ∧ h = subgroupA''Flip}) := by
  let S : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    {h | ∃ α : ℝˣ, h = subgroupA α} ∪
    {h | ∃ ν : ℝ, h = subgroupN ν} ∪
    {h | moebiusAct σ h (0, 1) = (0, 1) ∧
        cliffNormSq (moebiusDenom σ h (0, 1)) ≠ 0} ∪
    {h | σ = 1 ∧ h = subgroupA''Flip}
  have hA : ∀ α : ℝˣ, subgroupA α ∈ Subgroup.closure S := fun α =>
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨α, rfl⟩)))
  have hN : ∀ ν : ℝ, subgroupN ν ∈ Subgroup.closure S := fun ν =>
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨ν, rfl⟩)))
  have hN1 : ∀ g₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffNormSq (moebiusDenom σ g₁ (0, 1)) ≠ 0 → g₁ ∈ Subgroup.closure S := by
    intro g₁ hden
    obtain ⟨α, ν, h, hg, hfix⟩ := sl2_factor_axb_fix σ hσ g₁ hden
    rw [hg]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (hA α) (hN ν)) ?_
    have hden_an : cliffNormSq (moebiusDenom σ (subgroupA α * subgroupN ν)⁻¹
        (moebiusAct σ g₁ (0, 1))) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom]
      have h10 : ((subgroupA α * subgroupN ν)⁻¹).1 1 0 = 0 := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_10, subgroupA_entry_11, subgroupN_entry_00, subgroupN_entry_10]
        ring
      have h11 : ((subgroupA α * subgroupN ν)⁻¹).1 1 1 = ((α⁻¹ : ℝˣ) : ℝ) := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupA_entry_00, subgroupA_entry_01, subgroupN_entry_00, subgroupN_entry_10]
        ring
      rw [h10, h11, zero_mul, zero_add]
      simp
    have hcoc := cliffNormSq_moebiusDenom_mul σ (subgroupA α * subgroupN ν)⁻¹ g₁ (0, 1) hden
    have hg_an : (subgroupA α * subgroupN ν)⁻¹ * g₁ = h := by
      rw [hg, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hg_an] at hcoc
    have hden_h : cliffNormSq (moebiusDenom σ h (0, 1)) ≠ 0 := by
      intro h0
      rw [h0] at hcoc
      have hzero : cliffNormSq (moebiusDenom σ (subgroupA α * subgroupN ν)⁻¹
          (moebiusAct σ g₁ (0, 1))) * cliffNormSq (moebiusDenom σ g₁ (0, 1)) = 0 := by
        simpa using hcoc.symm
      rw [mul_eq_zero] at hzero
      rcases hzero with hbad | hbad
      · exact hden_an hbad
      · exact hden hbad
    rcases hfix with hfix1 | ⟨rfl, hfixneg⟩
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨hfix1, hden_h⟩))
    · have hflip : subgroupA''Flip ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inr ⟨rfl, rfl⟩)
      have hden_flip : cliffNormSq (moebiusDenom 1 subgroupA''Flip (0, -1)) ≠ 0 := by
        rw [cliffNormSq_moebiusDenom]
        simp [subgroupA''Flip, weylJ]
      have hprod_fix : moebiusAct 1 (subgroupA''Flip * h) (0, 1) = (0, 1) := by
        rw [← moebiusAct_mul 1 subgroupA''Flip h (0, 1) hden_h, hfixneg]
        exact moebiusAct_hyperbolic_flip.2
      have hprod_den : cliffNormSq (moebiusDenom 1 (subgroupA''Flip * h) (0, 1)) ≠ 0 := by
        rw [← cliffNormSq_moebiusDenom_mul 1 subgroupA''Flip h (0, 1) hden_h, hfixneg]
        exact mul_ne_zero hden_flip hden_h
      have hprod : subgroupA''Flip * h ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inl (Or.inr ⟨hprod_fix, hprod_den⟩))
      have hflip_inv : h = subgroupA''Flip⁻¹ * (subgroupA''Flip * h) := by simp
      rw [hflip_inv]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hflip) hprod
  by_cases hg_den : cliffNormSq (moebiusDenom σ g (0, 1)) ≠ 0
  · exact hN1 g hg_den
  · push Not at hg_den
    have hD_eq : cliffNormSq (moebiusDenom σ g (0, 1)) = g.1 1 1 ^ 2 - σ * g.1 1 0 ^ 2 := by
      rw [cliffNormSq_moebiusDenom]; ring
    rw [hD_eq] at hg_den
    have hc_ne : g.1 1 0 ≠ 0 := by
      intro hc0
      have hd0 : g.1 1 1 = 0 := by
        rw [hc0, zero_pow two_ne_zero, mul_zero, sub_zero, sq_eq_zero_iff] at hg_den
        exact hg_den
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two g.1]; exact g.prop
      simp [hc0, hd0] at hdet
    have hexists : ∃ ν : ℝ, (g.1 1 0 * ν + g.1 1 1) ^ 2 - σ * g.1 1 0 ^ 2 ≠ 0 := by
      by_cases h1 : g.1 1 0 * 1 + 2 * g.1 1 1 = 0
      · refine ⟨-1, ?_⟩
        have hid : (g.1 1 0 * (-1) + g.1 1 1) ^ 2 - σ * g.1 1 0 ^ 2 =
            g.1 1 0 * (g.1 1 0 - 2 * g.1 1 1) := by
          linear_combination hg_den
        rw [hid]
        have hne : g.1 1 0 - 2 * g.1 1 1 ≠ 0 := fun h0 => hc_ne (by linarith)
        exact mul_ne_zero hc_ne hne
      · refine ⟨1, ?_⟩
        have hid : (g.1 1 0 * 1 + g.1 1 1) ^ 2 - σ * g.1 1 0 ^ 2 =
            g.1 1 0 * (g.1 1 0 * 1 + 2 * g.1 1 1) := by
          linear_combination hg_den
        rw [hid]
        exact mul_ne_zero hc_ne h1
    obtain ⟨ν, hν⟩ := hexists
    have hden_gN : cliffNormSq (moebiusDenom σ (g * subgroupN ν) (0, 1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom]
      have h10 : (g * subgroupN ν).1 1 0 = g.1 1 0 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupN_entry_00, subgroupN_entry_10]
        ring
      have h11 : (g * subgroupN ν).1 1 1 = g.1 1 0 * ν + g.1 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          subgroupN_entry_01, subgroupN_entry_11]
        ring
      rw [h10, h11]
      convert hν using 1
      ring
    have hmem : g * subgroupN ν ∈ Subgroup.closure S := hN1 (g * subgroupN ν) hden_gN
    have hgn : g = (g * subgroupN ν) * (subgroupN ν)⁻¹ := by simp
    rw [hgn]
    exact Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (hN ν))

end FixSubgroups

/-! ### 3. Cycles and Their `SL(2, ℝ)`-Invariance (§2.5) -/

section CyclesAndInvariance

/-- Homogeneous parameters `(k, l, n, m)` of a cycle in `ℝ^σ` (Definition 2.1,
`parabolic1.tex:1596`). -/
@[ext]
structure CycleCoeffs (R : Type*) where
  /-- Quadratic coefficient `k` of `u² - σ v²`. -/
  k : R
  /-- Horizontal linear coefficient `l` (with `-2 l u` in the cycle quadric). -/
  l : R
  /-- Vertical linear coefficient `n` (with `-2 n v` in the cycle quadric). -/
  n : R
  /-- Constant term `m` of the cycle quadric. -/
  m : R

/-- Real quadratic form `k(u² - σ v²) - 2 l u - 2 n v + m` defining a cycle in `ℝ^σ`
(Definition 2.1, Eq. (2.10b), `parabolic1.tex:1596,1606`). -/
def cycleQuadric {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R) (p : R × R) : R :=
  c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 - 2 * c.n * p.2 + c.m

theorem cycleQuadric_def {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R) (p : R × R) :
    cycleQuadric σ c p =
      c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 - 2 * c.n * p.2 + c.m := by rfl

/-- The Clifford equation `-k w² - 2(l u + n v) + m = 0` matches `cycleQuadric σ c p = 0`
(Eq. (2.10a), `parabolic1.tex:1601`). -/
theorem cycleQuadric_iff_clifford {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R)
    (p : R × R) :
    cycleQuadric σ c p = 0 ↔
      -(algebraMap R (EPHClifford R σ) c.k * planeVec R σ p ^ 2) -
          algebraMap R (EPHClifford R σ) (2 * (c.l * p.1 + c.n * p.2)) +
          algebraMap R (EPHClifford R σ) c.m = 0 := by
  have hw2 : planeVec R σ p ^ 2 = algebraMap R (EPHClifford R σ) (-(p.1 ^ 2) + σ * p.2 ^ 2) := by
    rw [sq, planeVec_mul_self]
    ext <;> simp
    ring
  rw [hw2, ← map_mul, ← map_neg, ← map_sub, ← map_add]
  have hid : -(c.k * (-(p.1 ^ 2) + σ * p.2 ^ 2)) - 2 * (c.l * p.1 + c.n * p.2) + c.m =
      cycleQuadric σ c p := by
    simp only [cycleQuadric]
    ring
  rw [hid]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    simpa using congrArg cliffRe h

/-- The pure Clifford equation `K w² + L w - w L + M = 0` with `K = -k e₀₁`, `L = -n e₀ + l e₁`,
`M = m e₀₁` is equivalent to `cycleQuadric σ c p = 0` (Eq. (2.10c),
`parabolic1.tex:1612`). -/
theorem cycleQuadric_iff_compl {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R)
    (p : R × R) :
    cycleQuadric σ c p = 0 ↔
      (-(c.k • e₀₁ R σ)) * planeVec R σ p ^ 2 +
          (-(c.n • e₀ R σ) + c.l • e₁ R σ) * planeVec R σ p -
          planeVec R σ p * (-(c.n • e₀ R σ) + c.l • e₁ R σ) +
          c.m • e₀₁ R σ = 0 := by
  have heval :
      (-(c.k • e₀₁ R σ)) * planeVec R σ p ^ 2 +
          (-(c.n • e₀ R σ) + c.l • e₁ R σ) * planeVec R σ p -
          planeVec R σ p * (-(c.n • e₀ R σ) + c.l • e₁ R σ) +
          c.m • e₀₁ R σ =
        cycleQuadric σ c p • e₀₁ R σ := by
    apply ephClifford_ext <;> simp [cycleQuadric, sq] <;> ring
  rw [heval]
  constructor
  · intro h; rw [h, zero_smul]
  · intro h
    simpa using congrArg cliffE01 h

/-- Elliptic cycle (`σ = -1`, `k ≠ 0`) is a circle with center `(l/k, n/k)` and squared radius
`(l² + n² - k m) / k²`. -/
theorem cycleQuadric_elliptic_circle (c : CycleCoeffs ℝ) (hk : c.k ≠ 0) (p : ℝ × ℝ) :
    cycleQuadric (-1 : ℝ) c p = 0 ↔
      (p.1 - c.l / c.k) ^ 2 + (p.2 - c.n / c.k) ^ 2 =
        (c.l ^ 2 + c.n ^ 2 - c.k * c.m) / c.k ^ 2 := by
  have hdiff :
      (p.1 - c.l / c.k) ^ 2 + (p.2 - c.n / c.k) ^ 2 -
          (c.l ^ 2 + c.n ^ 2 - c.k * c.m) / c.k ^ 2 =
        cycleQuadric (-1 : ℝ) c p / c.k := by
    simp only [cycleQuadric]
    field_simp [hk]
    ring
  rw [← sub_eq_zero (b := (c.l ^ 2 + c.n ^ 2 - c.k * c.m) / c.k ^ 2), hdiff, div_eq_zero_iff]
  simp [hk]

/-- Parabolic cycle (`σ = 0`, `k ≠ 0`, `n ≠ 0`) is a parabola with vertical axis `u = l/k` and
focus `(l/k, m/(2n) - l²/(2nk) + n/(2k))`. -/
theorem cycleQuadric_parabolic_parabola (c : CycleCoeffs ℝ) (hk : c.k ≠ 0) (hn : c.n ≠ 0)
    (p : ℝ × ℝ) :
    cycleQuadric (0 : ℝ) c p = 0 ↔
      (p.1 - c.l / c.k) ^ 2 +
          (p.2 - (c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) + c.n / (2 * c.k))) ^ 2 =
        (p.2 - (c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) - c.n / (2 * c.k))) ^ 2 := by
  have hdiff :
      (p.1 - c.l / c.k) ^ 2 +
            (p.2 - (c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) + c.n / (2 * c.k))) ^ 2 -
          (p.2 - (c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) - c.n / (2 * c.k))) ^ 2 =
        cycleQuadric (0 : ℝ) c p / c.k := by
    simp only [cycleQuadric]
    field_simp [hk, hn]
    ring
  rw [← sub_eq_zero (b := (p.2 - (c.m / (2 * c.n) - c.l ^ 2 / (2 * c.n * c.k) -
    c.n / (2 * c.k))) ^ 2), hdiff, div_eq_zero_iff]
  simp [hk]

/-- Hyperbolic cycle (`σ = 1`, `k ≠ 0`) is a rectangular hyperbola with center `(l/k, -n/k)` and
vertical axis of symmetry `u = l/k`. -/
theorem cycleQuadric_hyperbolic_hyperbola (c : CycleCoeffs ℝ) (hk : c.k ≠ 0) (p : ℝ × ℝ) :
    cycleQuadric (1 : ℝ) c p = 0 ↔
      (p.1 - c.l / c.k) ^ 2 - (p.2 + c.n / c.k) ^ 2 =
        (c.l ^ 2 - c.n ^ 2 - c.k * c.m) / c.k ^ 2 := by
  have hdiff :
      (p.1 - c.l / c.k) ^ 2 - (p.2 + c.n / c.k) ^ 2 -
          (c.l ^ 2 - c.n ^ 2 - c.k * c.m) / c.k ^ 2 =
        cycleQuadric (1 : ℝ) c p / c.k := by
    simp only [cycleQuadric]
    field_simp [hk]
    ring
  rw [← sub_eq_zero (b := (c.l ^ 2 - c.n ^ 2 - c.k * c.m) / c.k ^ 2), hdiff, div_eq_zero_iff]
  simp [hk]

/-- Action of `g ∈ SL(2, R)` on cycle parameters `(k, l, n, m)` induced by `M₂(Cl(bs))` matrix
conjugation `g C g⁻¹`. -/
def transformCycleCoeffs {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) : CycleCoeffs R :=
  let a := g.1 0 0
  let b := g.1 0 1
  let cc := g.1 1 0
  let d := g.1 1 1
  { k := d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m
    l := b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m
    n := c.n
    m := b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m }

@[simp]
theorem transformCycleCoeffs_k {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (transformCycleCoeffs c g).k =
      g.1 1 1 ^ 2 * c.k + 2 * g.1 1 0 * g.1 1 1 * c.l + g.1 1 0 ^ 2 * c.m := by rfl

@[simp]
theorem transformCycleCoeffs_l {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (transformCycleCoeffs c g).l =
      g.1 0 1 * g.1 1 1 * c.k + (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) * c.l +
        g.1 0 0 * g.1 1 0 * c.m := by rfl

@[simp]
theorem transformCycleCoeffs_n {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (transformCycleCoeffs c g).n = c.n := by rfl

@[simp]
theorem transformCycleCoeffs_m {R : Type*} [CommRing R] (c : CycleCoeffs R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (transformCycleCoeffs c g).m =
      g.1 0 1 ^ 2 * c.k + 2 * g.1 0 0 * g.1 0 1 * c.l + g.1 0 0 ^ 2 * c.m := by rfl

/-- Exact covariance identity `D * Q(g·c, g·p) = Q(c, p)` where
`D = cliffNormSq (moebiusDenom σ g p)` (Lemma 2.7,
`parabolic1.tex:1679`). -/
theorem cycleQuadric_transformCycleCoeffs {K : Type*} [Field K] (σ : K) (c : CycleCoeffs K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hden : cliffNormSq (moebiusDenom σ g p) ≠ 0) :
    cliffNormSq (moebiusDenom σ g p) *
        cycleQuadric σ (transformCycleCoeffs c g) (moebiusAct σ g p) =
      cycleQuadric σ c p := by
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
  simp only [cycleQuadric, transformCycleCoeffs]
  rw [moebiusAct_fst, moebiusAct_snd]
  have hnum_id :
      ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 - σ * p.2 ^ 2 =
        ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2) * D := by
    have had : a * (cc * p.1 + d) - cc * (a * p.1 + b) = 1 := by
      linear_combination hdet
    calc
      ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 - σ * p.2 ^ 2 =
        ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 -
          σ * (a * (cc * p.1 + d) - cc * (a * p.1 + b)) ^ 2 * p.2 ^ 2 := by
        rw [had, one_pow, mul_one]
      _ = ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2) * D := by
        simp only [D]
        ring
  have hk_id : (d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * a ^ 2 -
      2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (a * cc) +
      (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * cc ^ 2 = c.k := by
    linear_combination c.k * (a * d - b * cc + 1) * hdet
  have hl_id : (d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * (a * b) -
      (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (a * d + b * cc) +
      (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * (cc * d) = -c.l := by
    linear_combination -c.l * (a * d - b * cc + 1) * hdet
  have hm_id : (d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * b ^ 2 -
      2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (b * d) +
      (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * d ^ 2 = c.m := by
    linear_combination c.m * (a * d - b * cc + 1) * hdet
  change D * ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) *
      ((((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) / D) ^ 2 -
        σ * (p.2 / D) ^ 2) -
      2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) *
        (((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) / D) -
      2 * c.n * (p.2 / D) + (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m)) =
    c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 - 2 * c.n * p.2 + c.m
  field_simp [hD_ne]
  have h1 : (d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) *
      (((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) ^ 2 - σ * p.2 ^ 2) =
      D * ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) *
        ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2)) := by
    rw [hnum_id]; ring
  have hmid :
      ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) *
            ((a * p.1 + b) ^ 2 - σ * (a * p.2) ^ 2) -
          2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) *
            ((a * p.1 + b) * (cc * p.1 + d) - σ * a * cc * p.2 ^ 2) -
          2 * c.n * p.2 + (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * D) =
        c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 - 2 * c.n * p.2 + c.m := by
    calc
      _ = ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * a ^ 2 -
            2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (a * cc) +
            (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * cc ^ 2) * (p.1 ^ 2 - σ * p.2 ^ 2) +
          2 * ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * (a * b) -
            (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (a * d + b * cc) +
            (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * (cc * d)) * p.1 -
          2 * c.n * p.2 +
          ((d ^ 2 * c.k + 2 * cc * d * c.l + cc ^ 2 * c.m) * b ^ 2 -
            2 * (b * d * c.k + (a * d + b * cc) * c.l + a * cc * c.m) * (b * d) +
            (b ^ 2 * c.k + 2 * a * b * c.l + a ^ 2 * c.m) * d ^ 2) := by
        simp only [D]
        ring
      _ = c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 - 2 * c.n * p.2 + c.m := by
        rw [hk_id, hl_id, hm_id]
        ring
  linear_combination h1 + D * hmid

/-- Möbius transformations in `SL(2, K)` preserve the family of cycles in `K × K` (Lemma 2.7,
`parabolic1.tex:1679`): for `c` and `g ∈ SL(2, K)`,
`c' = transformCycleCoeffs c g` satisfies
`cycleQuadric σ c p = 0 ↔ cycleQuadric σ c' (moebiusAct σ g p) = 0` when `cliffNormSq ≠ 0`. -/
theorem moebiusAct_preserves_cycles {K : Type*} [Field K] (σ : K) (c : CycleCoeffs K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ c' : CycleCoeffs K, ∀ p : K × K,
      cliffNormSq (moebiusDenom σ g p) ≠ 0 →
      (cycleQuadric σ c p = 0 ↔ cycleQuadric σ c' (moebiusAct σ g p) = 0) := by
  refine ⟨transformCycleCoeffs c g, fun p hden => ?_⟩
  rw [← cycleQuadric_transformCycleCoeffs σ c g p hden, mul_eq_zero]
  simp only [hden, false_or]

end CyclesAndInvariance

end Papers.arxiv_math_0512416
