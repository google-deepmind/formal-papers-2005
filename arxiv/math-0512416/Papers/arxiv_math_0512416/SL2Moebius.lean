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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_math_0512416.CliffordAlgebra

/-!
# `SL(2, R)` Clifford Realization, Möbius Action, and Iwasawa Decomposition

This module formalizes §2.1–§2.2 of Vladimir V. Kisil's *Erlangen Program at Large-1: Geometry of
Invariants* (`arXiv:math/0512416`) under standard Lean axioms:

1. **Clifford matrix realization of `SL(2, R)`**: `sl2ToClifford σ g` realizing
   `[[a, b], [c, d]] ∈ SL(2, R)` as `[[a, b e₀], [-c e₀, d]] ∈ M₂(Cl(σ))`, its monoid
   homomorphism `sl2ToCliffordHom`, inverse formula `sl2ToClifford_inv`, and injectivity.
2. **Clifford Möbius action on `K × K`**: `moebiusNumer`, `moebiusDenom`, `moebiusCliff`,
   coordinate Möbius action `moebiusAct`, explicit rational formulas `moebiusAct_fst` and
   `moebiusAct_snd`, complex specialization `moebiusAct_elliptic_complex`, denominator norm-squared
   cocycle `cliffNormSq_moebiusDenom_mul`, and the left action law `moebiusAct_mul` (together with
   its elliptic specialization `moebiusAct_mul_elliptic` on `Im(z) > 0`).
3. **Iwasawa `A N K` decomposition**: `subgroupA`, `subgroupN`, `subgroupK`, normalization of `N`
   by `A`, Clifford realization `sl2ToClifford_subgroupK`, and the explicit `SL(2, ℝ)` Iwasawa
   factorization `iwasawa_decomposition`.

## Main declarations

- `Papers.arxiv_math_0512416.sl2ToClifford`,
  `Papers.arxiv_math_0512416.sl2ToCliffordHom`,
  `Papers.arxiv_math_0512416.sl2ToClifford_injective`.
- `Papers.arxiv_math_0512416.moebiusNumer`,
  `Papers.arxiv_math_0512416.moebiusDenom`,
  `Papers.arxiv_math_0512416.moebiusCliff`,
  `Papers.arxiv_math_0512416.moebiusAct`,
  `Papers.arxiv_math_0512416.moebiusAct_elliptic_complex`,
  `Papers.arxiv_math_0512416.moebiusAct_mul`,
  `Papers.arxiv_math_0512416.moebiusAct_mul_elliptic`.
- `Papers.arxiv_math_0512416.subgroupA`,
  `Papers.arxiv_math_0512416.subgroupN`,
  `Papers.arxiv_math_0512416.subgroupK`,
  `Papers.arxiv_math_0512416.iwasawa_decomposition`.

## Source correspondence

- `parabolic1.tex`, §2.1 (Section 2.1, lines 1215–1286) and §2.2
  (Section 2.2).

## Formalization notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### `SL(2, R)` Clifford Realization and Möbius Action -/

section SL2AndMoebius

/-- Realization of `g = [[a, b], [c, d]] ∈ SL(2, R)` as `[[a, b e₀], [-c e₀, d]]` in
`M₂(Cl(σ))` (Eq. (2.3), `parabolic1.tex:1215`). -/
def sl2ToClifford {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) (EPHClifford R σ) :=
  !![algebraMap R (EPHClifford R σ) (g.1 0 0), g.1 0 1 • e₀ R σ;
     -(g.1 1 0 • e₀ R σ), algebraMap R (EPHClifford R σ) (g.1 1 1)]

theorem sl2ToClifford_def {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ g =
      !![algebraMap R (EPHClifford R σ) (g.1 0 0), g.1 0 1 • e₀ R σ;
         -(g.1 1 0 • e₀ R σ), algebraMap R (EPHClifford R σ) (g.1 1 1)] := by rfl

@[simp]
theorem sl2ToClifford_one {R : Type*} [CommRing R] (σ : R) :
    sl2ToClifford σ (1 : Matrix.SpecialLinearGroup (Fin 2) R) = 1 := by
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;> simp [sl2ToClifford]

@[simp]
theorem sl2ToClifford_mul {R : Type*} [CommRing R] (σ : R)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ (g₁ * g₂) = sl2ToClifford σ g₁ * sl2ToClifford σ g₂ := by
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [sl2ToClifford, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
  all_goals ring

/-- Bundled monoid homomorphism `SL(2, R) →* M₂(Cl(σ))`. -/
def sl2ToCliffordHom (R : Type*) [CommRing R] (σ : R) :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix (Fin 2) (Fin 2) (EPHClifford R σ) where
  toFun := sl2ToClifford σ
  map_one' := sl2ToClifford_one σ
  map_mul' := sl2ToClifford_mul σ

@[simp]
theorem sl2ToCliffordHom_apply {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToCliffordHom R σ g = sl2ToClifford σ g := by rfl

theorem sl2ToClifford_inv {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ g⁻¹ =
      !![algebraMap R (EPHClifford R σ) (g.1 1 1), -(g.1 0 1 • e₀ R σ);
         g.1 1 0 • e₀ R σ, algebraMap R (EPHClifford R σ) (g.1 0 0)] := by
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [sl2ToClifford, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

@[simp]
theorem sl2ToClifford_mul_inv {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ g * sl2ToClifford σ g⁻¹ = 1 := by
  rw [← sl2ToClifford_mul, mul_inv_cancel, sl2ToClifford_one]

@[simp]
theorem sl2ToClifford_inv_mul {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2ToClifford σ g⁻¹ * sl2ToClifford σ g = 1 := by
  rw [← sl2ToClifford_mul, inv_mul_cancel, sl2ToClifford_one]

/-- `sl2ToClifford σ` is injective over every commutative ring `R`. -/
theorem sl2ToClifford_injective {R : Type*} [CommRing R] (σ : R) :
    Function.Injective (sl2ToClifford (R := R) σ) := by
  intro g₁ g₂ h
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [sl2ToClifford] using congrArg cliffRe (congrFun (congrFun h 0) 0)
  · simpa [sl2ToClifford] using congrArg cliffE0 (congrFun (congrFun h 0) 1)
  · have h10 := congrArg cliffE0 (congrFun (congrFun h 1) 0)
    simp only [sl2ToClifford, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, map_smul,
      cliffE0_e₀, smul_eq_mul, mul_one, neg_inj] at h10
    exact h10
  · simpa [sl2ToClifford] using congrArg cliffRe (congrFun (congrFun h 1) 1)

/-- Numerator `a w + b e₀` of the Clifford Möbius transformation. -/
@[expose]
def moebiusNumer {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) : EPHClifford R σ :=
  algebraMap R (EPHClifford R σ) (g.1 0 0) * planeVec R σ p + g.1 0 1 • e₀ R σ

/-- Denominator `-c e₀ w + d` of the Clifford Möbius transformation. -/
@[expose]
def moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) : EPHClifford R σ :=
  -(g.1 1 0 • e₀ R σ) * planeVec R σ p + algebraMap R (EPHClifford R σ) (g.1 1 1)

@[simp]
theorem cliffRe_moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffRe (moebiusDenom σ g p) = g.1 1 0 * p.1 + g.1 1 1 := by
  simp only [moebiusDenom, map_add, cliffRe_mul, map_neg, map_smul, cliffRe_e₀, cliffE0_e₀,
    cliffE1_e₀, cliffE01_e₀, cliffRe_planeVec, cliffE0_planeVec, cliffE1_planeVec,
    cliffE01_planeVec, cliffRe_algebraMap, smul_eq_mul]
  ring

@[simp]
theorem cliffE0_moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffE0 (moebiusDenom σ g p) = 0 := by simp [moebiusDenom]

@[simp]
theorem cliffE1_moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffE1 (moebiusDenom σ g p) = 0 := by simp [moebiusDenom]

@[simp]
theorem cliffE01_moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffE01 (moebiusDenom σ g p) = -(g.1 1 0 * p.2) := by
  simp only [moebiusDenom, map_add, cliffE01_mul, map_neg, map_smul, cliffRe_e₀, cliffE0_e₀,
    cliffE1_e₀, cliffE01_e₀, cliffRe_planeVec, cliffE0_planeVec, cliffE1_planeVec,
    cliffE01_planeVec, cliffE01_algebraMap, smul_eq_mul]
  ring

@[simp]
theorem cliffNormSq_moebiusDenom {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffNormSq (moebiusDenom σ g p) =
      (g.1 1 0 * p.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * p.2) ^ 2 := by
  simp only [cliffNormSq_def, cliffRe_moebiusDenom, cliffE0_moebiusDenom, cliffE1_moebiusDenom,
    cliffE01_moebiusDenom]
  ring

/-- Raw Clifford Möbius quotient `(a w + b e₀) * (-c e₀ w + d)⁻¹` in `EPHClifford K σ`
(Eq. (2.3), `parabolic1.tex:1215`). -/
@[expose]
def moebiusCliff {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) : EPHClifford K σ :=
  cliffDiv (moebiusNumer σ g p) (moebiusDenom σ g p)

@[simp]
theorem cliffRe_moebiusCliff {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    cliffRe (moebiusCliff σ g p) = 0 := by
  simp [moebiusCliff, cliffDiv_def, cliffInv_def, moebiusNumer]

@[simp]
theorem cliffE01_moebiusCliff {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    cliffE01 (moebiusCliff σ g p) = 0 := by
  simp [moebiusCliff, cliffDiv_def, cliffInv_def, moebiusNumer]

/-- Coordinate Möbius action of `SL(2, K)` on the plane `K × K` with signature `σ`
(Eq. (2.3), `parabolic1.tex:1215`). -/
@[expose]
def moebiusAct {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) : K × K :=
  (cliffE0 (moebiusCliff σ g p), cliffE1 (moebiusCliff σ g p))

/-- The Clifford Möbius quotient always lies in the vector subspace `range (planeVec K σ)`. -/
@[simp]
theorem planeVec_moebiusAct {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    planeVec K σ (moebiusAct σ g p) = moebiusCliff σ g p := by
  ext <;> simp [moebiusAct]

theorem moebiusCliff_mem_range_planeVec {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    moebiusCliff σ g p ∈ Set.range (planeVec K σ) :=
  ⟨moebiusAct σ g p, planeVec_moebiusAct σ g p⟩

theorem moebiusAct_fst {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    (moebiusAct σ g p).1 =
      ((g.1 0 0 * p.1 + g.1 0 1) * (g.1 1 0 * p.1 + g.1 1 1) -
        σ * g.1 0 0 * g.1 1 0 * p.2 ^ 2) /
        ((g.1 1 0 * p.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * p.2) ^ 2) := by
  simp only [moebiusAct, moebiusCliff, cliffDiv_def, cliffInv_def, cliffE0_mul, cliffRe_cliffConj,
    cliffE0_cliffConj, cliffE1_cliffConj, cliffE01_cliffConj, cliffRe_moebiusDenom,
    cliffE0_moebiusDenom, cliffE1_moebiusDenom, cliffE01_moebiusDenom, cliffNormSq_moebiusDenom,
    moebiusNumer, map_add, cliffRe_algebraMap, cliffE0_algebraMap, cliffE1_algebraMap,
    cliffE01_algebraMap, cliffRe_planeVec, cliffE0_planeVec, cliffE1_planeVec, cliffE01_planeVec,
    cliffRe_e₀, cliffE0_e₀, cliffE1_e₀, cliffE01_e₀, div_eq_inv_mul, Algebra.smul_def,
    cliffRe_mul, cliffE1_mul, cliffE01_mul]
  ring

theorem moebiusAct_snd {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    (moebiusAct σ g p).2 =
      p.2 / ((g.1 1 0 * p.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * p.2) ^ 2) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  simp only [moebiusAct, moebiusCliff, cliffDiv_def, cliffInv_def, cliffE1_mul, cliffRe_cliffConj,
    cliffE0_cliffConj, cliffE1_cliffConj, cliffE01_cliffConj, cliffRe_moebiusDenom,
    cliffE0_moebiusDenom, cliffE1_moebiusDenom, cliffE01_moebiusDenom, cliffNormSq_moebiusDenom,
    moebiusNumer, map_add, cliffRe_algebraMap, cliffE0_algebraMap, cliffE1_algebraMap,
    cliffE01_algebraMap, cliffRe_planeVec, cliffE0_planeVec, cliffE1_planeVec, cliffE01_planeVec,
    cliffRe_e₀, cliffE0_e₀, cliffE1_e₀, cliffE01_e₀, div_eq_inv_mul, Algebra.smul_def,
    cliffRe_mul, cliffE0_mul, cliffE01_mul]
  linear_combination ((g.1 1 0 * p.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * p.2) ^ 2)⁻¹ * p.2 * hdet

@[simp]
theorem moebiusAct_one {K : Type*} [Field K] (σ : K) (p : K × K) :
    moebiusAct σ 1 p = p := by
  ext
  · simp [moebiusAct_fst]
  · simp [moebiusAct_snd]

/-- Elliptic complex specialization (`σ = -1` over `ℝ`): `moebiusAct (-1) g (z.re, z.im)`
agrees with the standard complex Möbius transformation `(a z + b) / (c z + d)`. -/
theorem moebiusAct_elliptic_complex (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℂ) :
    ((moebiusAct (-1 : ℝ) g (z.re, z.im)).1 : ℂ) +
        ((moebiusAct (-1 : ℝ) g (z.re, z.im)).2 : ℂ) * Complex.I =
      ((g.1 0 0 : ℂ) * z + g.1 0 1) / ((g.1 1 0 : ℂ) * z + g.1 1 1) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  set w : ℂ := (g.1 1 0 : ℂ) * z + g.1 1 1
  have hnorm : Complex.normSq w = (g.1 1 0 * z.re + g.1 1 1) ^ 2 -
      (-1 : ℝ) * (g.1 1 0 * z.im) ^ 2 := by
    simp only [w, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    ring
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, hnorm]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.conj_re,
      Complex.conj_im, moebiusAct_fst, w, Complex.add_im, Complex.mul_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.conj_re,
      Complex.conj_im, moebiusAct_snd, w, Complex.add_re, Complex.mul_re]
    set D : ℝ := (g.1 1 0 * z.re + g.1 1 1) ^ 2 - (-1 : ℝ) * (g.1 1 0 * z.im) ^ 2
    calc
      z.im / D = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * z.im * D⁻¹ := by
        rw [hdet, one_mul, div_eq_mul_inv]
      _ = _ := by ring

/-- Algebraic composition identity for Möbius numerators matching `2 × 2` Clifford
matrix multiplication. -/
theorem moebiusNumer_mul_eq {K : Type*} [Field K] (σ : K)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hd₂ : cliffNormSq (moebiusDenom σ g₂ p) ≠ 0) :
    moebiusNumer σ g₁ (moebiusAct σ g₂ p) =
      moebiusNumer σ (g₁ * g₂) p * cliffInv (moebiusDenom σ g₂ p) := by
  rw [moebiusNumer, planeVec_moebiusAct, moebiusCliff, cliffDiv_def]
  have h1 : g₁.1 0 1 • e₀ K σ =
      (g₁.1 0 1 • e₀ K σ * moebiusDenom σ g₂ p) * cliffInv (moebiusDenom σ g₂ p) := by
    rw [mul_assoc, mul_cliffInv hd₂, mul_one]
  conv_lhs => rw [h1]
  rw [← mul_assoc (algebraMap K _ (g₁.1 0 0)), ← add_mul]
  congr 1
  ext <;> simp [moebiusNumer, moebiusDenom, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem moebiusDenom_mul_eq {K : Type*} [Field K] (σ : K)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hd₂ : cliffNormSq (moebiusDenom σ g₂ p) ≠ 0) :
    moebiusDenom σ g₁ (moebiusAct σ g₂ p) =
      moebiusDenom σ (g₁ * g₂) p * cliffInv (moebiusDenom σ g₂ p) := by
  rw [moebiusDenom, planeVec_moebiusAct, moebiusCliff, cliffDiv_def]
  have h1 : algebraMap K (EPHClifford K σ) (g₁.1 1 1) =
      (algebraMap K (EPHClifford K σ) (g₁.1 1 1) * moebiusDenom σ g₂ p) *
        cliffInv (moebiusDenom σ g₂ p) := by
    rw [mul_assoc, mul_cliffInv hd₂, mul_one]
  conv_lhs => rw [h1]
  rw [← mul_assoc (-(g₁.1 1 0 • e₀ K σ)), ← add_mul]
  congr 1
  ext <;> simp [moebiusNumer, moebiusDenom, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Cocycle law for `cliffNormSq ∘ moebiusDenom`. -/
theorem cliffNormSq_moebiusDenom_mul {K : Type*} [Field K] (σ : K)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hd₂ : cliffNormSq (moebiusDenom σ g₂ p) ≠ 0) :
    cliffNormSq (moebiusDenom σ g₁ (moebiusAct σ g₂ p)) * cliffNormSq (moebiusDenom σ g₂ p) =
      cliffNormSq (moebiusDenom σ (g₁ * g₂) p) := by
  have h := congrArg cliffNormSq (moebiusDenom_mul_eq σ g₁ g₂ p hd₂)
  rw [cliffNormSq_mul, cliffInv_def, cliffNormSq_smul, cliffNormSq_cliffConj] at h
  rw [h, mul_assoc, mul_assoc]
  have hcancel : (cliffNormSq (moebiusDenom σ g₂ p))⁻¹ ^ 2 *
      (cliffNormSq (moebiusDenom σ g₂ p) * cliffNormSq (moebiusDenom σ g₂ p)) = 1 := by
    rw [← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd₂)]
  rw [hcancel, mul_one]

/-- Left action law `g₁ (g₂ p) = (g₁ g₂) p` wherever the intermediate denominator `moebiusDenom`
at `(g₂, p)` has nonzero Clifford norm (Eq. (2.3), `parabolic1.tex:1215`). -/
theorem moebiusAct_mul {K : Type*} [Field K] (σ : K)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K)
    (hd₂ : cliffNormSq (moebiusDenom σ g₂ p) ≠ 0) :
    moebiusAct σ g₁ (moebiusAct σ g₂ p) = moebiusAct σ (g₁ * g₂) p := by
  apply planeVec_injective K σ
  rw [planeVec_moebiusAct, planeVec_moebiusAct, moebiusCliff, moebiusCliff,
    moebiusNumer_mul_eq σ g₁ g₂ p hd₂, moebiusDenom_mul_eq σ g₁ g₂ p hd₂]
  have hcinv : cliffNormSq (cliffInv (moebiusDenom σ g₂ p)) ≠ 0 := by
    rw [cliffInv_def, cliffNormSq_smul, cliffNormSq_cliffConj, inv_pow]
    have hpow : (cliffNormSq (moebiusDenom σ g₂ p) ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 hd₂)
    exact mul_ne_zero hpow hd₂
  exact cliffDiv_mul_right _ _ hcinv

theorem cliffNormSq_moebiusDenom_pos_of_neg {σ : ℝ} (hσ : σ < 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    0 < cliffNormSq (moebiusDenom σ g p) := by
  rw [cliffNormSq_moebiusDenom]
  by_cases hc : g.1 1 0 = 0
  · have hd : g.1 1 1 ≠ 0 := by
      intro hd0
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two g.1]
        exact g.prop
      simp [hc, hd0] at hdet
    simp only [hc, zero_mul, zero_add]
    have hsq : 0 < g.1 1 1 ^ 2 := sq_pos_of_ne_zero hd
    linarith
  · have hcp : g.1 1 0 * p.2 ≠ 0 := mul_ne_zero hc hp.ne'
    have hpos : 0 < (-σ) * (g.1 1 0 * p.2) ^ 2 :=
      mul_pos (neg_pos.mpr hσ) (sq_pos_of_ne_zero hcp)
    linarith [sq_nonneg (g.1 1 0 * p.1 + g.1 1 1)]

theorem moebiusAct_mul_elliptic
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    moebiusAct (-1 : ℝ) g₁ (moebiusAct (-1 : ℝ) g₂ p) = moebiusAct (-1 : ℝ) (g₁ * g₂) p :=
  moebiusAct_mul (-1 : ℝ) g₁ g₂ p
    (cliffNormSq_moebiusDenom_pos_of_neg (by norm_num) g₂ hp).ne'

/-! #### Iwasawa `A N K` Subgroups and Decomposition of `SL(2, ℝ)` -/

/-- Diagonal Iwasawa subgroup element `diag(α⁻¹, α)` in `SL(2, R)` (Eq. (2.4),
`parabolic1.tex:1255`). -/
@[expose] def subgroupA {R : Type*} [CommRing R] (α : Rˣ) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![((α⁻¹ : Rˣ) : R), 0; 0, (α : R)], by simp [Matrix.det_fin_two_of]⟩

/-- Upper unipotent Iwasawa subgroup element `[[1, ν], [0, 1]]` in `SL(2, R)`
(Eq. (2.4), `parabolic1.tex:1255`). -/
@[expose] def subgroupN {R : Type*} [CommRing R] (ν : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, ν; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Maximal compact rotation subgroup element `[[cos ϕ, sin ϕ], [-sin ϕ, cos ϕ]]` in
`SL(2, ℝ)` (Eq. (2.4), `parabolic1.tex:1255`). -/
@[expose] noncomputable def subgroupK (ϕ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos ϕ, Real.sin ϕ; -Real.sin ϕ, Real.cos ϕ], by
    rw [Matrix.det_fin_two_of]
    nlinarith [Real.cos_sq_add_sin_sq ϕ]⟩

@[simp]
theorem subgroupK_entry_00 (ϕ : ℝ) : (subgroupK ϕ).1 0 0 = Real.cos ϕ := by rfl

@[simp]
theorem subgroupK_entry_01 (ϕ : ℝ) : (subgroupK ϕ).1 0 1 = Real.sin ϕ := by rfl

@[simp]
theorem subgroupK_entry_10 (ϕ : ℝ) : (subgroupK ϕ).1 1 0 = -Real.sin ϕ := by rfl

@[simp]
theorem subgroupK_entry_11 (ϕ : ℝ) : (subgroupK ϕ).1 1 1 = Real.cos ϕ := by rfl

@[simp]
theorem subgroupA_one {R : Type*} [CommRing R] : subgroupA (1 : Rˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [subgroupA]

@[simp]
theorem subgroupA_mul {R : Type*} [CommRing R] (α β : Rˣ) :
    subgroupA α * subgroupA β = subgroupA (α * β) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subgroupA, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

@[simp]
theorem subgroupN_zero {R : Type*} [CommRing R] : subgroupN (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [subgroupN]

@[simp]
theorem subgroupN_add {R : Type*} [CommRing R] (ν₁ ν₂ : R) :
    subgroupN ν₁ * subgroupN ν₂ = subgroupN (ν₁ + ν₂) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subgroupN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp]
theorem subgroupK_zero : subgroupK 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [subgroupK]

@[simp]
theorem subgroupK_add (ϕ₁ ϕ₂ : ℝ) :
    subgroupK ϕ₁ * subgroupK ϕ₂ = subgroupK (ϕ₁ + ϕ₂) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp; simp only [subgroupK, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_add, Real.sin_add]; ring)

theorem subgroupA_normalize_subgroupN {R : Type*} [CommRing R] (α : Rˣ) (ν : R) :
    subgroupA α * subgroupN ν * (subgroupA α)⁻¹ = subgroupN (((α⁻¹ : Rˣ) : R) ^ 2 * ν) := by
  have hinv : (subgroupA α)⁻¹ = subgroupA α⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, subgroupA_mul, mul_inv_cancel, subgroupA_one]
  rw [hinv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subgroupA, subgroupN, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem sl2ToClifford_subgroupK (σ ϕ : ℝ) :
    sl2ToClifford σ (subgroupK ϕ) =
      !![algebraMap ℝ (EPHClifford ℝ σ) (Real.cos ϕ), Real.sin ϕ • e₀ ℝ σ;
         Real.sin ϕ • e₀ ℝ σ, algebraMap ℝ (EPHClifford ℝ σ) (Real.cos ϕ)] := by
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;> simp [sl2ToClifford, subgroupK]

private lemma exists_angle_of_unit_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ ϕ : ℝ, Real.cos ϕ = x ∧ Real.sin ϕ = y ∧ (0 < x → ϕ = Real.arcsin y) := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x]
  by_cases hxpos : 0 < x
  · refine ⟨Real.arcsin y, ?_, Real.sin_arcsin hy1 hy2, fun _ => rfl⟩
    rw [Real.cos_arcsin]
    have hy_eq : 1 - y ^ 2 = x ^ 2 := by linarith
    rw [hy_eq, Real.sqrt_sq hxpos.le]
  · refine ⟨if 0 ≤ y then Real.arccos x else -Real.arccos x, ?_, ?_, ?_⟩
    · split_ifs
      · exact Real.cos_arccos hx1 hx2
      · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · have hsq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
        rw [Real.sin_arccos]
        have h1 : 1 - x ^ 2 = y ^ 2 := by linarith
        rw [h1, Real.sq_sqrt (sq_nonneg y)]
      have hsin_nn : 0 ≤ Real.sin (Real.arccos x) := by
        rw [Real.sin_arccos]
        exact Real.sqrt_nonneg _
      split_ifs with hy0
      · exact (sq_eq_sq₀ hsin_nn hy0).mp hsq
      · have hy_neg : 0 ≤ -y := by linarith
        rw [Real.sin_neg]
        have hneg := (sq_eq_sq₀ hsin_nn hy_neg).mp (by linarith)
        linarith
    · intro hpos
      exact False.elim (hxpos hpos)

/-- Explicit Iwasawa `A N K` decomposition (Eq. (2.4), `parabolic1.tex:1255`)
of every `g ∈ SL(2, ℝ)` into `subgroupA α`, `subgroupN ν`, and `subgroupK ϕ` matching the
explicit parameterization (Eq. (2.5), `parabolic1.tex:1272`) when `d > 0`
(extended smoothly to all `(c, d) ≠ (0, 0)`). -/
theorem iwasawa_decomposition (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ (α : ℝˣ) (ν ϕ : ℝ), (0 < (α : ℝ)) ∧
      (α : ℝ) = Real.sqrt (g.1 1 0 ^ 2 + g.1 1 1 ^ 2) ∧
      (0 < g.1 1 1 → ϕ = -Real.arctan (g.1 1 0 / g.1 1 1)) ∧
      g = subgroupA α * subgroupN ν * subgroupK ϕ := by
  set c := g.1 1 0
  set d := g.1 1 1
  set a := g.1 0 0
  set b := g.1 0 1
  have hdet : a * d - b * c = 1 := by
    rw [← Matrix.det_fin_two g.1]
    exact g.prop
  have hcd_ne : c ^ 2 + d ^ 2 ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    simp [hc0, hd0] at hdet
  have hcd_pos : 0 < c ^ 2 + d ^ 2 :=
    lt_of_le_of_ne (by positivity) hcd_ne.symm
  set r : ℝ := Real.sqrt (c ^ 2 + d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hcd_pos
  have hr_sq : r ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hcd_pos.le
  set α : ℝˣ := Units.mk0 r hr_pos.ne'
  set ν : ℝ := a * c + b * d
  have hunit : (d / r) ^ 2 + (-c / r) ^ 2 = 1 := by
    field_simp [hr_pos.ne']
    linarith [hr_sq]
  obtain ⟨ϕ, hcos, hsin, hdϕ⟩ := exists_angle_of_unit_circle hunit
  refine ⟨α, ν, ϕ, hr_pos, rfl, ?_, ?_⟩
  · intro hdpos
    have hdx_pos : 0 < d / r := div_pos hdpos hr_pos
    rw [hdϕ hdx_pos, neg_div, Real.arcsin_neg]
    have htan_eq : (c / r) / Real.sqrt (1 - (c / r) ^ 2) = c / d := by
      have h1 : 1 - (c / r) ^ 2 = (d / r) ^ 2 := by
        have hsq : (-c / r) ^ 2 = (c / r) ^ 2 := by ring
        linarith [hunit, hsq]
      rw [h1, Real.sqrt_sq hdx_pos.le]
      field_simp [hr_pos.ne', hdpos.ne']
    have hc_lt : |c / r| < 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
      have hc2 : c ^ 2 < c ^ 2 + d ^ 2 := by nlinarith [sq_pos_of_pos hdpos]
      calc |c| = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
        _ < Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg c) hc2
    rw [Real.arcsin_eq_arctan (abs_lt.mp hc_lt), htan_eq]
  · apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have ha_id : r⁻¹ * (d / r) + r⁻¹ * ν * (-(-c / r)) = a := by
      have h1 : d + ν * c = a * r ^ 2 := by
        calc
          d + ν * c = d * (a * d - b * c) + (a * c + b * d) * c := by rw [hdet, mul_one]
          _ = a * (c ^ 2 + d ^ 2) := by ring
          _ = a * r ^ 2 := by rw [hr_sq]
      field_simp [hr_pos.ne']
      linarith
    have hb_id : r⁻¹ * (-c / r) + r⁻¹ * ν * (d / r) = b := by
      have h1 : -c + ν * d = b * r ^ 2 := by
        calc
          -c + ν * d = -c * (a * d - b * c) + (a * c + b * d) * d := by rw [hdet, mul_one]
          _ = b * (c ^ 2 + d ^ 2) := by ring
          _ = b * r ^ 2 := by rw [hr_sq]
      field_simp [hr_pos.ne']
      linarith
    have hα : (α : ℝ) = r := by rfl
    have hαinv : ((α⁻¹ : ℝˣ) : ℝ) = r⁻¹ := by rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [subgroupA, subgroupN, subgroupK, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, hcos, hsin, hα, hαinv]
    · dsimp
      change a = r⁻¹ * 1 * (d / r) + (r⁻¹ * ν + 0 * 1) * (-(-c / r))
      linear_combination -ha_id
    · dsimp
      change b = r⁻¹ * 1 * (-c / r) + (r⁻¹ * ν + 0 * 1) * (d / r)
      linear_combination -hb_id
    · dsimp
      change c = 0 * 1 * (d / r) + (0 * ν + r * 1) * (-(-c / r))
      field_simp [hr_pos.ne']
      ring
    · dsimp
      change d = 0 * 1 * (-c / r) + (0 * ν + r * 1) * (d / r)
      field_simp [hr_pos.ne']
      ring

end SL2AndMoebius

end Papers.arxiv_math_0512416
