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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_math_0512416.MetricsConformality

/-!
# Global Properties, Compactification, and Cayley Transforms

Formalization of §7 (§7.1–§7.2) and §8 (§8.1–§8.2) of Vladimir V. Kisil's
*Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416`) under standard Lean
axioms:
- **§7.1 Compactification**: `zeroRadiusCycleInf`, `projZeroRadiusCycleInf`, `unitCycle`,
  `zeroRadiusCycle_origin_tfae`, `ephQuadricSurface`, `stereographicLift`, `stereographicProj`.
- **§7.2 Upper half-plane & double cover**: `moebiusAct_elliptic_upperHalfPlane`,
  `moebiusAct_parabolic_upperHalfPlane`, `moebiusAct_hyperbolic_upperHalfPlane_to_any`,
  `timeReversalMat`, `HypDoubleCover`, `hypDoubleAct`, `hypUpperHalfCover`, `hypConformalDisk`,
  `hypConformalCircle`.
- **§8.1 Elliptic & hyperbolic Cayley**: `cayleyMat`, `cayleyAct`, `cayleyConjSL2`, `sl2ToSU11`,
  `cayley_diagonalizations`, `cayley_elliptic_unitDisk_and_transitivity`,
  `cayley_hyperbolic_unitCircle_and_transitivity`, `hypCayleyAct`, `hypCayleyConjAct`,
  `hypCayleyConjAct_hypCayleyAct`, `mem_hypConformalDisk_hypCayleyConjAct_iff`,
  `mem_hypConformalCircle_hypCayleyConjAct_iff`.
- **§8.2 Parabolic Cayley**: `parabCayleyAct`, `parabCayley_unitDisk_eCenter`,
  `parabCayley_unitDisk_hFocus`, `parabCayley_unitDisk_pFocus`, `parabCayley_nOrbits_concentric`,
  `parabCayley_nPrimeOrbits_pFocus_equidistant`, `cayleyCandidate_mul_conj`.

## Main declarations

- `Papers.arxiv_math_0512416.zeroRadiusCycleInf`,
  `Papers.arxiv_math_0512416.projZeroRadiusCycleInf`,
  `Papers.arxiv_math_0512416.stereographic_quadric_correspondence`.
- `Papers.arxiv_math_0512416.moebiusAct_hyperbolic_upperHalfPlane_to_any`,
  `Papers.arxiv_math_0512416.HypDoubleCover`, `Papers.arxiv_math_0512416.hypDoubleAct`.
- `Papers.arxiv_math_0512416.cayleyAct`, `Papers.arxiv_math_0512416.cayleyConjSL2`,
  `Papers.arxiv_math_0512416.sl2ToSU11`, `Papers.arxiv_math_0512416.hypCayleyConjAct`,
  `Papers.arxiv_math_0512416.hypCayleyConjAct_hypCayleyAct`,
  `Papers.arxiv_math_0512416.mem_hypConformalDisk_hypCayleyConjAct_iff`,
  `Papers.arxiv_math_0512416.mem_hypConformalCircle_hypCayleyConjAct_iff`,
  `Papers.arxiv_math_0512416.parabCayleyAct`.

## Source correspondence

- `parabolic1.tex`, §7 and §8.1–§8.2.

## Formalization notes

Verified counterexamples for §8.1–§8.2 discrepancies: `errata_eq_cayley_hyp_counterexample`,
`errata_lemma8_2_2_counterexample`, and `errata_lemma8_2_3_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Compactification of `ℝ^σ` (§7.1, Definition 7.1 & Lemma 7.1) -/

section Compactification

/-- Zero-radius cycle at infinity `Z_∞ = (0, 0, 0, 1)` (Definition 7.1, `parabolic1.tex:3689`). -/
def zeroRadiusCycleInf (R : Type*) [CommRing R] : CycleCoeffs R := ⟨0, 0, 0, 1⟩
theorem zeroRadiusCycleInf_def (R : Type*) [CommRing R] :
    zeroRadiusCycleInf R = ⟨0, 0, 0, 1⟩ := by rfl
@[simp] theorem zeroRadiusCycleInf_k (R : Type*) [CommRing R] :
    (zeroRadiusCycleInf R).k = 0 := by rfl
@[simp] theorem zeroRadiusCycleInf_l (R : Type*) [CommRing R] :
    (zeroRadiusCycleInf R).l = 0 := by rfl
@[simp] theorem zeroRadiusCycleInf_n (R : Type*) [CommRing R] :
    (zeroRadiusCycleInf R).n = 0 := by rfl
@[simp] theorem zeroRadiusCycleInf_m (R : Type*) [CommRing R] :
    (zeroRadiusCycleInf R).m = 1 := by rfl
theorem zeroRadiusCycleInf_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    zeroRadiusCycleInf R ≠ 0 := fun h => by have hm := congrArg CycleCoeffs.m h; simp at hm
@[simp] theorem cycleQuadric_zeroRadiusCycleInf {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cycleQuadric σ (zeroRadiusCycleInf R) p = 1 := by simp [cycleQuadric_def]

/-- Projective zero-radius cycle at infinity `[0 : 0 : 0 : 1] ∈ ℙ³(K)` (Definition 7.1). -/
def projZeroRadiusCycleInf (K : Type*) [Field K] : ProjCycle K :=
  Projectivization.mk K (zeroRadiusCycleInf K) (zeroRadiusCycleInf_ne_zero K)
theorem projZeroRadiusCycleInf_def (K : Type*) [Field K] : projZeroRadiusCycleInf K =
    Projectivization.mk K (zeroRadiusCycleInf K) (zeroRadiusCycleInf_ne_zero K) := by rfl

/-- The projective zero-radius cycle at infinity has empty point locus (Definition 7.1,
`parabolic1.tex:3689`). -/
@[simp] theorem projCycleLocus_projZeroRadiusCycleInf {K : Type*} [Field K] (σ : K) :
    projCycleLocus σ (projZeroRadiusCycleInf K) = ∅ := by
  ext p; rw [projZeroRadiusCycleInf_def, mem_projCycleLocus_iff_mk]; simp

/-- A nonzero tuple `(k, l, n, m)` represents `projZeroRadiusCycleInf K` iff `(k, l, n) = 0`. -/
theorem projCycle_mk_eq_projZeroRadiusCycleInf_iff {K : Type*} [Field K] (c : CycleCoeffs K)
    (hc : c ≠ 0) :
    Projectivization.mk K c hc = projZeroRadiusCycleInf K ↔ c.k = 0 ∧ c.l = 0 ∧ c.n = 0 := by
  rw [projZeroRadiusCycleInf_def, Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨hk, hl, hn⟩ => ?_⟩
  · have hk := congrArg CycleCoeffs.k hu; have hl := congrArg CycleCoeffs.l hu
    have hn := congrArg CycleCoeffs.n hu
    simp [Units.smul_def, smul_eq_mul] at hk hl hn; exact ⟨hk.symm, hl.symm, hn.symm⟩
  · have hm : c.m ≠ 0 := fun hm0 => hc (by ext <;> simp [hk, hl, hn, hm0])
    exact ⟨Units.mk0 c.m hm, by ext <;> simp [Units.smul_def, smul_eq_mul, hk, hl, hn]⟩

/-- Uniqueness of `projZeroRadiusCycleInf K` as the only element with `(k, l, n) = (0, 0, 0)`. -/
theorem projCycle_eq_projZeroRadiusCycleInf_iff {K : Type*} [Field K] (q : ProjCycle K) :
    (q.rep.k = 0 ∧ q.rep.l = 0 ∧ q.rep.n = 0) ↔ q = projZeroRadiusCycleInf K := by
  conv_rhs => rw [← Projectivization.mk_rep q]
  exact (projCycle_mk_eq_projZeroRadiusCycleInf_iff q.rep q.rep_ne_zero).symm

/-- The unit cycle `(1, 0, 0, -1)` defining `u² - σ v² - 1 = 0`. -/
def unitCycle (R : Type*) [CommRing R] : CycleCoeffs R := ⟨1, 0, 0, -1⟩
theorem unitCycle_def (R : Type*) [CommRing R] : unitCycle R = ⟨1, 0, 0, -1⟩ := by rfl
@[simp] theorem unitCycle_k (R : Type*) [CommRing R] : (unitCycle R).k = 1 := by rfl
@[simp] theorem unitCycle_l (R : Type*) [CommRing R] : (unitCycle R).l = 0 := by rfl
@[simp] theorem unitCycle_n (R : Type*) [CommRing R] : (unitCycle R).n = 0 := by rfl
@[simp] theorem unitCycle_m (R : Type*) [CommRing R] : (unitCycle R).m = -1 := by rfl
theorem unitCycle_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : unitCycle R ≠ 0 :=
  fun h => by have hk := congrArg CycleCoeffs.k h; simp at hk
@[simp] theorem cycleDet_unitCycle {R : Type*} [CommRing R] (σ_c s : R) :
    cycleDet σ_c s (unitCycle R) = 1 := by simp [cycleDet_def]
@[simp] theorem cycleFracDenom_unitCycle {R : Type*} [CommRing R] (σ s : R) (p : R × R) :
    cycleFracDenom σ s (unitCycle R) p = planeVec R σ p := by
  rw [cycleFracDenom_eq_planeVec]; simp
theorem cycleFracAct_unitCycle {K : Type*} [Field K] (σ s : K) (p : K × K) :
    cycleFracAct σ s (unitCycle K) p =
      (p.1 / (p.1 ^ 2 - σ * p.2 ^ 2), p.2 / (p.1 ^ 2 - σ * p.2 ^ 2)) :=
  Prod.ext (by simp [cycleFracAct_fst]) (by simp [cycleFracAct_snd])

/-- Reflection of `Z_σ(0, 0) = (1, 0, 0, 0)` in `unitCycle R` yields `Z_∞ = (0, 0, 0, 1)`. -/
theorem unitCycle_conj_zeroRadiusCycle_origin {R : Type*} [CommRing R] (σ σ_c s₁ s : R) :
    cycleConjCoeffs σ_c s₁ s (unitCycle R) (zeroRadiusCycle σ (0, 0)) = zeroRadiusCycleInf R ∧
    fscMatrix σ_c s₁ (unitCycle R) * fscMatrix σ_c s (zeroRadiusCycle σ (0, 0)) *
        fscMatrix σ_c s₁ (unitCycle R) = fscMatrix σ_c s (zeroRadiusCycleInf R) :=
  ⟨by ext <;> simp, Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;>
    (apply ephClifford_ext <;> simp [fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Explicit image of `Z_σ(p)` under cycle conjugation by `unitCycle R`. -/
theorem unitCycle_conj_zeroRadiusCycle {R : Type*} [CommRing R] (σ σ_c s₁ s : R) (p : R × R) :
    cycleConjCoeffs σ_c s₁ s (unitCycle R) (zeroRadiusCycle σ p) =
      ⟨p.1 ^ 2 - σ * p.2 ^ 2, p.1, s ^ 2 * p.2, 1⟩ := by ext <;> simp; ring

/-- Equivalence of light-cone / zero-radius singularities for inversion in `unitCycle K`. -/
theorem zeroRadiusCycle_origin_tfae {K : Type*} [Field K] (σ σ_c s₁ : K) {s : K} (hs : s ^ 2 = 1)
    (p : K × K) :
    (cycleQuadric σ (zeroRadiusCycle σ (0, 0)) p = 0 ↔ p.1 ^ 2 - σ * p.2 ^ 2 = 0) ∧
    (IsCycleOrthogonal σ s (zeroRadiusCycle σ p) (zeroRadiusCycle σ (0, 0)) ↔
      p.1 ^ 2 - σ * p.2 ^ 2 = 0) ∧
    (cliffNormSq (cycleFracDenom σ s (unitCycle K) p) = 0 ↔ p.1 ^ 2 - σ * p.2 ^ 2 = 0) ∧
    (cliffNormSq (planeVec K σ p) = 0 ↔ p.1 ^ 2 - σ * p.2 ^ 2 = 0) ∧
    (IsCycleOrthogonal σ_c s (cycleConjCoeffs σ_c s₁ s (unitCycle K) (zeroRadiusCycle σ p))
        (zeroRadiusCycleInf K) ↔ p.1 ^ 2 - σ * p.2 ^ 2 = 0) :=
  ⟨by simp [cycleQuadric_def], by rw [isCycleOrthogonal_iff_coeffs σ hs]; simp,
   by rw [cycleFracDenom_unitCycle, cliffNormSq_planeVec], by rw [cliffNormSq_planeVec],
   by rw [unitCycle_conj_zeroRadiusCycle, isCycleOrthogonal_iff_coeffs σ_c hs]; simp⟩

/-- Constant-curvature quadric model `x² - σ y² + z² = 1` in `ℝ³`. -/
def ephQuadricSurface (σ : ℝ) : Set (ℝ × ℝ × ℝ) := {q | q.1 ^ 2 - σ * q.2.1 ^ 2 + q.2.2 ^ 2 = 1}
theorem mem_ephQuadricSurface_iff (σ : ℝ) (q : ℝ × ℝ × ℝ) :
    q ∈ ephQuadricSurface σ ↔ q.1 ^ 2 - σ * q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := by rfl

/-- Inverse stereographic lift from `ℝ^σ` to `ephQuadricSurface σ` relative to `(0, 0, -1)`. -/
noncomputable def stereographicLift (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let D := 1 + p.1 ^ 2 - σ * p.2 ^ 2
  (2 * p.1 / D, 2 * p.2 / D, (1 - (p.1 ^ 2 - σ * p.2 ^ 2)) / D)
theorem stereographicLift_def (σ : ℝ) (p : ℝ × ℝ) : stereographicLift σ p =
    let D := 1 + p.1 ^ 2 - σ * p.2 ^ 2
    (2 * p.1 / D, 2 * p.2 / D, (1 - (p.1 ^ 2 - σ * p.2 ^ 2)) / D) := by rfl

/-- Stereographic projection `(x, y, z) ↦ (x / (1 + z), y / (1 + z))` away from `z = -1`. -/
noncomputable def stereographicProj (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / (1 + q.2.2), q.2.1 / (1 + q.2.2))
theorem stereographicProj_def (q : ℝ × ℝ × ℝ) :
    stereographicProj q = (q.1 / (1 + q.2.2), q.2.1 / (1 + q.2.2)) := by rfl

/-- Bijectivity and hyperplane-cycle correspondence for the stereographic quadric model
(Lemma 7.1, `parabolic1.tex:3696,3750`). -/
theorem stereographic_quadric_correspondence (σ : ℝ) :
    (∀ p : ℝ × ℝ, 1 + p.1 ^ 2 - σ * p.2 ^ 2 ≠ 0 → stereographicLift σ p ∈ ephQuadricSurface σ ∧
      1 + (stereographicLift σ p).2.2 ≠ 0 ∧ stereographicProj (stereographicLift σ p) = p) ∧
    (∀ q ∈ ephQuadricSurface σ, 1 + q.2.2 ≠ 0 →
      1 + (stereographicProj q).1 ^ 2 - σ * (stereographicProj q).2 ^ 2 ≠ 0 ∧
      stereographicLift σ (stereographicProj q) = q) ∧
    (∀ (c : CycleCoeffs ℝ) (q : ℝ × ℝ × ℝ), q ∈ ephQuadricSurface σ → 1 + q.2.2 ≠ 0 →
      (cycleQuadric σ c (stereographicProj q) = 0 ↔
        (c.m + c.k) - 2 * c.l * q.1 - 2 * c.n * q.2.1 + (c.m - c.k) * q.2.2 = 0)) ∧
    ({q ∈ ephQuadricSurface σ | ((zeroRadiusCycleInf ℝ).m + (zeroRadiusCycleInf ℝ).k) -
        2 * (zeroRadiusCycleInf ℝ).l * q.1 - 2 * (zeroRadiusCycleInf ℝ).n * q.2.1 +
        ((zeroRadiusCycleInf ℝ).m - (zeroRadiusCycleInf ℝ).k) * q.2.2 = 0} =
      {q : ℝ × ℝ × ℝ | q.2.2 = -1 ∧ q.1 ^ 2 - σ * q.2.1 ^ 2 = 0}) := by
  have hnorm : ∀ q ∈ ephQuadricSurface σ, 1 + q.2.2 ≠ 0 →
      (stereographicProj q).1 ^ 2 - σ * (stereographicProj q).2 ^ 2 =
        (1 - q.2.2) / (1 + q.2.2) := fun q hq hz => by
    rw [mem_ephQuadricSurface_iff] at hq; rw [stereographicProj_def]; dsimp; field_simp [hz]
    linarith
  refine ⟨fun p hD => ?_, fun q hq hz => ?_, fun c q hq hz => ?_, ?_⟩
  · have hz_eq : 1 + (stereographicLift σ p).2.2 = 2 / (1 + p.1 ^ 2 - σ * p.2 ^ 2) := by
      rw [stereographicLift_def]; dsimp; field_simp [hD]; ring
    refine ⟨by rw [mem_ephQuadricSurface_iff, stereographicLift_def]; dsimp; field_simp [hD]
               ring, by rw [hz_eq]; exact div_ne_zero two_ne_zero hD, ?_⟩
    rw [stereographicProj_def, hz_eq, stereographicLift_def]; exact Prod.ext
      (by dsimp; rw [div_div_div_cancel_right₀ hD, mul_div_cancel_left₀ _ two_ne_zero])
      (by dsimp; rw [div_div_div_cancel_right₀ hD, mul_div_cancel_left₀ _ two_ne_zero])
  · have hD_eq : 1 + (stereographicProj q).1 ^ 2 - σ * (stereographicProj q).2 ^ 2 =
        2 / (1 + q.2.2) := by rw [add_sub_assoc, hnorm q hq hz]; field_simp [hz]; ring
    refine ⟨by rw [hD_eq]; exact div_ne_zero two_ne_zero hz, ?_⟩
    rw [stereographicLift_def, hD_eq, hnorm q hq hz, stereographicProj_def]
    exact Prod.ext (by dsimp; field_simp [hz])
      (Prod.ext (by dsimp; field_simp [hz]) (by dsimp; field_simp [hz]; ring))
  · rw [cycleQuadric_def, hnorm q hq hz, stereographicProj_def]; dsimp
    rw [show c.k * ((1 - q.2.2) / (1 + q.2.2)) - 2 * c.l * (q.1 / (1 + q.2.2)) -
        2 * c.n * (q.2.1 / (1 + q.2.2)) + c.m = ((c.m + c.k) - 2 * c.l * q.1 -
        2 * c.n * q.2.1 + (c.m - c.k) * q.2.2) / (1 + q.2.2) by field_simp [hz]; ring,
      div_eq_zero_iff]; simp [hz]
  · ext q; change (q ∈ ephQuadricSurface σ ∧ _) ↔ (q.2.2 = -1 ∧ q.1 ^ 2 - σ * q.2.1 ^ 2 = 0)
    rw [mem_ephQuadricSurface_iff]; simp only [zeroRadiusCycleInf_m, zeroRadiusCycleInf_k,
      zeroRadiusCycleInf_l, zeroRadiusCycleInf_n]
    exact ⟨fun ⟨hq, hz⟩ => ⟨by linarith, by rw [show q.2.2 = -1 by linarith] at hq; linarith⟩,
      fun ⟨hz1, _⟩ => ⟨by rw [hz1]; linarith, by linarith⟩⟩

end Compactification

/-! ### 2. General `2 × 2` Clifford Fractional Action, Upper Half-Plane & Double Cover (§7.2) -/

section UpperHalfPlaneAndDoubleCover

private def cliffMatNumer {R : Type*} [CommRing R] {σ : R}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford R σ)) (p : R × R) : EPHClifford R σ :=
  M 0 0 * planeVec R σ p + M 0 1

/-- Denominator `M₁₀ w + M₁₁` of the fractional-linear transformation of `M ∈ M₂(Cl(σ))`. -/
def cliffMatDenom {R : Type*} [CommRing R] {σ : R}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford R σ)) (p : R × R) : EPHClifford R σ :=
  M 1 0 * planeVec R σ p + M 1 1
theorem cliffMatDenom_def {R : Type*} [CommRing R] {σ : R}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford R σ)) (p : R × R) :
    cliffMatDenom M p = M 1 0 * planeVec R σ p + M 1 1 := by rfl
private def cliffMatCliff {K : Type*} [Field K] {σ : K}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K) : EPHClifford K σ :=
  cliffDiv (cliffMatNumer M p) (cliffMatDenom M p)

/-- Coordinate fractional-linear action of `M ∈ M₂(Cl(σ))` on `K × K`. -/
def cliffMatAct {K : Type*} [Field K] {σ : K}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K) : K × K :=
  let q := cliffDiv (M 0 0 * planeVec K σ p + M 0 1) (cliffMatDenom M p); (cliffE0 q, cliffE1 q)
theorem cliffMatAct_def {K : Type*} [Field K] {σ : K}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K) : cliffMatAct M p =
    let q := cliffDiv (M 0 0 * planeVec K σ p + M 0 1) (cliffMatDenom M p)
    (cliffE0 q, cliffE1 q) := by rfl
private lemma cliffMatAct_eq_div {K : Type*} [Field K] {σ : K}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K) :
    cliffMatAct M p =
      (cliffE0 (cliffMatNumer M p * cliffConj (cliffMatDenom M p)) /
        cliffNormSq (cliffMatDenom M p),
       cliffE1 (cliffMatNumer M p * cliffConj (cliffMatDenom M p)) /
         cliffNormSq (cliffMatDenom M p)) := by
  change (cliffE0 (cliffMatCliff M p), cliffE1 (cliffMatCliff M p)) = _
  rw [cliffMatCliff, cliffDiv_def, cliffInv_def, mul_smul_comm]; simp [div_eq_inv_mul]
private lemma planeVec_cliffMatAct_of_re_e01_zero {K : Type*} [Field K] {σ : K}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K)
    (hre : cliffRe (cliffMatNumer M p * cliffConj (cliffMatDenom M p)) = 0)
    (he01 : cliffE01 (cliffMatNumer M p * cliffConj (cliffMatDenom M p)) = 0) :
    planeVec K σ (cliffMatAct M p) = cliffMatCliff M p := by
  change planeVec K σ (cliffE0 (cliffMatCliff M p), cliffE1 (cliffMatCliff M p)) = _
  rw [cliffMatCliff, cliffDiv_def, cliffInv_def, mul_smul_comm]
  apply ephClifford_ext <;> simp [hre, he01]
@[simp] theorem cliffMatDenom_one {R : Type*} [CommRing R] {σ : R} (p : R × R) :
    cliffMatDenom (1 : Matrix (Fin 2) (Fin 2) (EPHClifford R σ)) p = 1 := by
  simp [cliffMatDenom_def]
@[simp] theorem cliffMatAct_one {K : Type*} [Field K] {σ : K} (p : K × K) :
    cliffMatAct (1 : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) p = p := by
  ext <;> simp [cliffMatAct_def, cliffMatDenom_def, cliffDiv_def]
@[simp] theorem cliffMatDenom_smul {R : Type*} [CommRing R] {σ : R} (r : R)
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford R σ)) (p : R × R) :
    cliffMatDenom (r • M) p = r • cliffMatDenom M p := by simp [cliffMatDenom_def, smul_add]
@[simp] theorem cliffMatAct_smul {K : Type*} [Field K] {σ : K} {r : K} (hr : r ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K) :
    cliffMatAct (r • M) p = cliffMatAct M p := by
  have hinv : cliffInv (r • cliffMatDenom M p) = r⁻¹ • cliffInv (cliffMatDenom M p) := by
    rw [cliffInv_def, cliffInv_def, cliffNormSq_smul, LinearMap.map_smul, smul_smul, smul_smul]
    congr 1; field_simp [hr]
  have hq : cliffMatCliff (r • M) p = cliffMatCliff M p := by
    rw [cliffMatCliff, cliffMatCliff, show cliffMatNumer (r • M) p = r • cliffMatNumer M p by
        simp [cliffMatNumer, smul_add], cliffMatDenom_smul, cliffDiv_def, cliffDiv_def, hinv,
      smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul]
  change (cliffE0 (cliffMatCliff (r • M) p), cliffE1 (cliffMatCliff (r • M) p)) =
    (cliffE0 (cliffMatCliff M p), cliffE1 (cliffMatCliff M p))
  rw [hq]
@[simp] theorem cliffMatDenom_sl2ToClifford {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (p : R × R) :
    cliffMatDenom (sl2ToClifford σ g) p = moebiusDenom σ g p := by
  rw [cliffMatDenom_def, sl2ToClifford_def]; rfl
@[simp] theorem cliffMatAct_sl2ToClifford {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    cliffMatAct (sl2ToClifford σ g) p = moebiusAct σ g p := by
  have hq : cliffMatCliff (sl2ToClifford σ g) p = moebiusCliff σ g p := by
    change cliffDiv _ _ = _; rw [cliffMatNumer, sl2ToClifford_def]; rfl
  change (cliffE0 (cliffMatCliff (sl2ToClifford σ g) p),
    cliffE1 (cliffMatCliff (sl2ToClifford σ g) p)) = _
  rw [hq]; rfl
private lemma cliffMatAct_mul_aux {K : Type*} [Field K] {σ : K}
    (A B : Matrix (Fin 2) (Fin 2) (EPHClifford K σ)) (p : K × K)
    (hB_den : cliffNormSq (cliffMatDenom B p) ≠ 0)
    (hB_vec : planeVec K σ (cliffMatAct B p) = cliffMatCliff B p) :
    cliffNormSq (cliffMatDenom (A * B) p) =
      cliffNormSq (cliffMatDenom A (cliffMatAct B p)) * cliffNormSq (cliffMatDenom B p) ∧
    cliffMatAct (A * B) p = cliffMatAct A (cliffMatAct B p) := by
  have hmul_B : planeVec K σ (cliffMatAct B p) * cliffMatDenom B p = cliffMatNumer B p := by
    rw [hB_vec, cliffMatCliff, cliffDiv_def, mul_assoc, cliffInv_mul hB_den, mul_one]
  have hrow : ∀ i : Fin 2, (A * B) i 0 * planeVec K σ p + (A * B) i 1 =
      (A i 0 * planeVec K σ (cliffMatAct B p) + A i 1) * cliffMatDenom B p := fun i => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    calc (A i 0 * B 0 0 + A i 1 * B 1 0) * planeVec K σ p + (A i 0 * B 0 1 + A i 1 * B 1 1)
      _ = A i 0 * cliffMatNumer B p + A i 1 * cliffMatDenom B p := by
            simp only [cliffMatNumer, cliffMatDenom_def]; noncomm_ring
      _ = (A i 0 * planeVec K σ (cliffMatAct B p) + A i 1) * cliffMatDenom B p := by
            rw [← hmul_B]; noncomm_ring
  have hnum : cliffMatNumer (A * B) p = cliffMatNumer A (cliffMatAct B p) * cliffMatDenom B p :=
    hrow 0
  have hden : cliffMatDenom (A * B) p =
      cliffMatDenom A (cliffMatAct B p) * cliffMatDenom B p := by
    rw [cliffMatDenom_def, cliffMatDenom_def]; exact hrow 1
  have hcliff : cliffMatCliff (A * B) p = cliffMatCliff A (cliffMatAct B p) := by
    rw [cliffMatCliff, cliffMatCliff, hnum, hden, cliffDiv_mul_right _ _ hB_den]
  exact ⟨by rw [hden, cliffNormSq_mul], by
    change (cliffE0 (cliffMatCliff (A * B) p), cliffE1 (cliffMatCliff (A * B) p)) =
      (cliffE0 (cliffMatCliff A (cliffMatAct B p)), cliffE1 (cliffMatCliff A (cliffMatAct B p)))
    rw [hcliff]⟩

/-- Elliptic invariance of the upper half-plane (Lemma 7.2, `parabolic1.tex:3772`): `SL(2, ℝ)`
preserves `{p | 0 < p.2}`. -/
theorem moebiusAct_elliptic_upperHalfPlane (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (p : ℝ × ℝ) (hp : 0 < p.2) : 0 < (moebiusAct (-1 : ℝ) g p).2 := by
  have hden := cliffNormSq_moebiusDenom_pos_of_neg (by norm_num : (-1 : ℝ) < 0) g hp
  rw [cliffNormSq_moebiusDenom] at hden; rw [moebiusAct_snd]; exact div_pos hp hden

/-- Parabolic invariance of the upper half-plane away from `g₁₀ u + g₁₁ = 0` (Lemma 7.2,
`parabolic1.tex:3772`). -/
theorem moebiusAct_parabolic_upperHalfPlane (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (p : ℝ × ℝ) (hp : 0 < p.2) (hden : g.1 1 0 * p.1 + g.1 1 1 ≠ 0) :
    0 < (moebiusAct (0 : ℝ) g p).2 := by
  rw [moebiusAct_snd]; exact div_pos hp (by simp [sq_pos_of_ne_zero hden])

private noncomputable def hypHalfPlaneFlipMat : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![-1, -Real.sqrt 2; Real.sqrt 2, 1], by
    rw [Matrix.det_fin_two_of]; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
private lemma exists_axb_from_origin_vertical (σ : ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) (q : ℝ × ℝ)
    (hq : 0 < ε * q.2) : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      0 < cliffNormSq (moebiusDenom σ g (0, ε)) ∧ moebiusAct σ g (0, ε) = q := by
  have hr_pos : 0 < Real.sqrt (ε * q.2) := Real.sqrt_pos.mpr hq
  let α : ℝˣ := Units.mk0 ((Real.sqrt (ε * q.2))⁻¹) (inv_ne_zero hr_pos.ne')
  have hdenA : 0 < cliffNormSq (moebiusDenom σ (subgroupA α) (0, ε)) := by
    rw [cliffNormSq_moebiusDenom, show (subgroupA α).1 1 0 = 0 from rfl,
      show (subgroupA α).1 1 1 = (Real.sqrt (ε * q.2))⁻¹ from rfl]
    linarith [sq_pos_of_ne_zero (inv_ne_zero hr_pos.ne')]
  have hactA : moebiusAct σ (subgroupA α) (0, ε) = (0, q.2) := by
    rw [moebiusAct_subgroupA]; refine Prod.ext (by simp) ?_
    dsimp; rw [show ((α⁻¹ : ℝˣ) : ℝ) = Real.sqrt (ε * q.2) by simp [α], Real.sq_sqrt hq.le]
    linear_combination q.2 * hε
  have hdenN : cliffNormSq (moebiusDenom σ (subgroupN q.1) (0, q.2)) = 1 := by
    rw [cliffNormSq_moebiusDenom, show (subgroupN q.1).1 1 0 = 0 from rfl,
      show (subgroupN q.1).1 1 1 = 1 from rfl]; norm_num
  exact ⟨subgroupN q.1 * subgroupA α,
    by rw [← cliffNormSq_moebiusDenom_mul σ (subgroupN q.1) (subgroupA α) (0, ε) hdenA.ne',
         hactA, hdenN, one_mul]; exact hdenA,
    by rw [← moebiusAct_mul σ (subgroupN q.1) (subgroupA α) (0, ε) hdenA.ne', hactA,
         moebiusAct_subgroupN]; simp⟩

/-- Hyperbolic non-invariance of the upper half-plane: any `p` with `0 < p.2` maps by a
non-singular `g ∈ SL(2, ℝ)` transformation to any `q` with `q.2 ≠ 0`. -/
theorem moebiusAct_hyperbolic_upperHalfPlane_to_any (p q : ℝ × ℝ) (hp : 0 < p.2) (hq : q.2 ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffNormSq (moebiusDenom (1 : ℝ) g p) ≠ 0 ∧ moebiusAct (1 : ℝ) g p = q := by
  obtain ⟨g₁, hg₁_pos, hg₁_act⟩ := exists_axb_from_origin_vertical 1 (one_pow 2) p (by linarith)
  have hone : cliffNormSq (moebiusDenom (1 : ℝ) 1 (0, 1)) = 1 := by
    rw [← cliffMatDenom_sl2ToClifford, sl2ToClifford_one, cliffMatDenom_one, cliffNormSq_one]
  have hg₁_inv_den : cliffNormSq (moebiusDenom (1 : ℝ) g₁⁻¹ p) ≠ 0 := by
    have h1 := cliffNormSq_moebiusDenom_mul (1 : ℝ) g₁⁻¹ g₁ (0, 1) hg₁_pos.ne'
    rw [inv_mul_cancel, hg₁_act, hone] at h1; exact left_ne_zero_of_mul_eq_one h1
  have hg₁_inv_act : moebiusAct (1 : ℝ) g₁⁻¹ p = (0, 1) := by
    have hm := moebiusAct_mul (1 : ℝ) g₁⁻¹ g₁ (0, 1) hg₁_pos.ne'
    rwa [inv_mul_cancel, moebiusAct_one, hg₁_act] at hm
  obtain ⟨h, hh_den, hh_act⟩ : ∃ h : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffNormSq (moebiusDenom (1 : ℝ) h (0, 1)) ≠ 0 ∧ moebiusAct (1 : ℝ) h (0, 1) = q := by
    rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
    · obtain ⟨g₂, hg₂_pos, hg₂_act⟩ :=
        exists_axb_from_origin_vertical 1 (by norm_num : (-1 : ℝ) ^ 2 = 1) q (by linarith)
      have hflip_den : cliffNormSq (moebiusDenom (1 : ℝ) hypHalfPlaneFlipMat (0, 1)) = -1 := by
        rw [cliffNormSq_moebiusDenom, show hypHalfPlaneFlipMat.1 1 0 = Real.sqrt 2 from rfl,
          show hypHalfPlaneFlipMat.1 1 1 = 1 from rfl]
        linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hflip_act : moebiusAct (1 : ℝ) hypHalfPlaneFlipMat (0, 1) = (0, -1) := Prod.ext
        (by rw [moebiusAct_fst, ← cliffNormSq_moebiusDenom, hflip_den,
              show hypHalfPlaneFlipMat.1 0 0 = -1 from rfl,
              show hypHalfPlaneFlipMat.1 0 1 = -Real.sqrt 2 from rfl,
              show hypHalfPlaneFlipMat.1 1 0 = Real.sqrt 2 from rfl,
              show hypHalfPlaneFlipMat.1 1 1 = 1 from rfl]; ring)
        (by rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom, hflip_den]; norm_num)
      exact ⟨g₂ * hypHalfPlaneFlipMat,
        by rw [← cliffNormSq_moebiusDenom_mul 1 g₂ hypHalfPlaneFlipMat (0, 1) (by linarith),
             hflip_act, hflip_den]; linarith,
        by rw [← moebiusAct_mul 1 g₂ hypHalfPlaneFlipMat (0, 1) (by linarith),
             hflip_act, hg₂_act]⟩
    · obtain ⟨g₂, hg₂_pos, hg₂_act⟩ :=
        exists_axb_from_origin_vertical 1 (one_pow 2) q (by linarith)
      exact ⟨g₂, hg₂_pos.ne', hg₂_act⟩
  exact ⟨h * g₁⁻¹, by rw [← cliffNormSq_moebiusDenom_mul 1 h g₁⁻¹ p hg₁_inv_den, hg₁_inv_act]
                      exact mul_ne_zero hh_den hg₁_inv_den,
    by rw [← moebiusAct_mul 1 h g₁⁻¹ p hg₁_inv_den, hg₁_inv_act, hh_act]⟩

/-- Continuous Clifford matrix family `[[1, -t e₁], [t e₁, 1]]` (`t ≥ 0`) in `M₂(Cl(1))`. -/
def timeReversalMat (t : ℝ) : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ 1) :=
  !![1, -(t • e₁ ℝ 1); t • e₁ ℝ 1, 1]
theorem timeReversalMat_def (t : ℝ) :
    timeReversalMat t = !![1, -(t • e₁ ℝ 1); t • e₁ ℝ 1, 1] := by rfl

/-- Coordinate action of `timeReversalMat t` on `ℝ^h`. -/
noncomputable def timeReversalAct (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := cliffMatAct (timeReversalMat t) p
theorem timeReversalAct_def (t : ℝ) (p : ℝ × ℝ) :
    timeReversalAct t p = cliffMatAct (timeReversalMat t) p := by rfl

/-- Explicit rational formula and continuous future-to-past reversal along `t ∈ [0, ∞)` for
`timeReversalAct`, together with the `subgroupK` path through the light cone at infinity. -/
theorem timeReversalAct_properties (t : ℝ) (p : ℝ × ℝ) :
    cliffNormSq (cliffMatDenom (timeReversalMat t) p) = (1 + t * p.2) ^ 2 - t ^ 2 * p.1 ^ 2 ∧
    timeReversalAct t p = ((1 + t ^ 2) * p.1 / ((1 + t * p.2) ^ 2 - t ^ 2 * p.1 ^ 2),
      (p.2 * (1 - t ^ 2) - t * (1 + p.1 ^ 2 - p.2 ^ 2)) / ((1 + t * p.2) ^ 2 - t ^ 2 * p.1 ^ 2)) ∧
    (0 ≤ t → 0 < cliffNormSq (cliffMatDenom (timeReversalMat t) (0, 1)) ∧
      timeReversalAct t (0, 1) = (0, (1 - t) / (1 + t))) ∧
    timeReversalAct 0 (0, 1) = (0, 1) ∧ timeReversalAct 2 (0, 1) = (0, -1 / 3) ∧
    (moebiusAct (1 : ℝ) (subgroupK 0) (0, 1) = (0, 1) ∧
      moebiusAct (1 : ℝ) (subgroupK (Real.pi / 2)) (0, 1) = (0, -1) ∧
      ∀ ϕ : ℝ, Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 ≠ 0 →
        (moebiusAct (1 : ℝ) (subgroupK ϕ) (0, 1)).2 ≠ 0) := by
  have hden : ∀ (s : ℝ) (q : ℝ × ℝ), cliffNormSq (cliffMatDenom (timeReversalMat s) q) =
      (1 + s * q.2) ^ 2 - s ^ 2 * q.1 ^ 2 := fun s q => by
    simp [cliffMatDenom_def, timeReversalMat_def, cliffNormSq_def, smul_eq_mul]; ring
  have hact : ∀ (s : ℝ) (q : ℝ × ℝ), timeReversalAct s q =
      ((1 + s ^ 2) * q.1 / ((1 + s * q.2) ^ 2 - s ^ 2 * q.1 ^ 2),
       (q.2 * (1 - s ^ 2) - s * (1 + q.1 ^ 2 - q.2 ^ 2)) /
         ((1 + s * q.2) ^ 2 - s ^ 2 * q.1 ^ 2)) := fun s q => by
    rw [timeReversalAct_def, cliffMatAct_eq_div, hden]
    refine Prod.ext (congrArg (· / _) ?_) (congrArg (· / _) ?_) <;>
      (simp [cliffMatNumer, cliffMatDenom_def, timeReversalMat_def]; ring)
  have ht01 : ∀ s : ℝ, 0 ≤ s → 0 < cliffNormSq (cliffMatDenom (timeReversalMat s) (0, 1)) ∧
      timeReversalAct s (0, 1) = (0, (1 - s) / (1 + s)) := fun s hs =>
    ⟨by rw [hden]; dsimp; nlinarith, by
      rw [hact]
      exact Prod.ext (by simp) (by dsimp; field_simp [(by linarith : 0 < 1 + s).ne']; ring)⟩
  refine ⟨hden t p, hact t p, ht01 t, (ht01 0 le_rfl).2.trans (by norm_num),
    (ht01 2 (by norm_num)).2.trans (by norm_num), by rw [subgroupK_zero, moebiusAct_one],
    Prod.ext (by rw [moebiusAct_subgroupK_fst]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two])
      (by rw [moebiusAct_subgroupK_snd]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]),
    fun ϕ hϕ => ?_⟩
  rw [moebiusAct_subgroupK_snd, show (-Real.sin ϕ * (0, 1).1 + Real.cos ϕ) ^ 2 -
    1 * (-Real.sin ϕ * (0, 1).2) ^ 2 = Real.cos ϕ ^ 2 - Real.sin ϕ ^ 2 by ring]
  exact div_ne_zero one_ne_zero hϕ

/-- The conformally invariant two-sheeted cover `ℝ̃^h = ℝ^h_+ ⊔ ℝ^h_-` (`Bool × (ℝ × ℝ)`). -/
abbrev HypDoubleCover : Type := Bool × (ℝ × ℝ)

/-- Lift of the `SL(2, ℝ)` Möbius action to `HypDoubleCover`. -/
noncomputable def hypDoubleAct (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover) : HypDoubleCover :=
  (if 0 < cliffNormSq (moebiusDenom (1 : ℝ) g x.2) then x.1 else !x.1, moebiusAct (1 : ℝ) g x.2)
theorem hypDoubleAct_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : HypDoubleCover) :
    hypDoubleAct g x = (if 0 < cliffNormSq (moebiusDenom (1 : ℝ) g x.2) then x.1 else !x.1,
      moebiusAct (1 : ℝ) g x.2) := by rfl

/-- The hyperbolic "upper" half-plane in `ℝ̃^h`: `{v > 0}` in `ℝ^h_+` and `{v < 0}` in `ℝ^h_-`. -/
def hypUpperHalfCover : Set HypDoubleCover := {x | if x.1 then 0 < x.2.2 else x.2.2 < 0}
theorem mem_hypUpperHalfCover_iff (x : HypDoubleCover) :
    x ∈ hypUpperHalfCover ↔ (if x.1 then 0 < x.2.2 else x.2.2 < 0) := by rfl

/-- The conformal unit disk `D̃` in `ℝ̃^h`: `{u² - v² > -1}` on `ℝ^h_+` / `< -1` on `ℝ^h_-`. -/
def hypConformalDisk : Set HypDoubleCover :=
  {x | if x.1 then -1 < x.2.1 ^ 2 - x.2.2 ^ 2 else x.2.1 ^ 2 - x.2.2 ^ 2 < -1}
theorem mem_hypConformalDisk_iff (x : HypDoubleCover) : x ∈ hypConformalDisk ↔
    (if x.1 then -1 < x.2.1 ^ 2 - x.2.2 ^ 2 else x.2.1 ^ 2 - x.2.2 ^ 2 < -1) := by rfl

/-- The conformal unit circle `T̃` in `ℝ̃^h`: two copies of `{u² - v² = -1}`. -/
def hypConformalCircle : Set HypDoubleCover := {x | x.2.1 ^ 2 - x.2.2 ^ 2 = -1}
theorem mem_hypConformalCircle_iff (x : HypDoubleCover) :
    x ∈ hypConformalCircle ↔ x.2.1 ^ 2 - x.2.2 ^ 2 = -1 := by rfl
@[simp] theorem hypDoubleAct_one (x : HypDoubleCover) : hypDoubleAct 1 x = x := by
  rw [hypDoubleAct_def, moebiusAct_one, ← cliffMatDenom_sl2ToClifford, sl2ToClifford_one,
    cliffMatDenom_one, cliffNormSq_one]; simp

private lemma bool_xor_pos {a b : ℝ} (x : Bool) (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a * b then x else !x) =
      (if 0 < a then (if 0 < b then x else !x) else !(if 0 < b then x else !x)) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · simp [h1.not_gt, h2.not_gt, mul_pos_of_neg_of_neg h1 h2]
  · simp [h1.not_gt, h2, (mul_neg_of_neg_of_pos h1 h2).not_gt]
  · simp [h1, h2.not_gt, (mul_neg_of_pos_of_neg h1 h2).not_gt]
  · simp [h1, h2, mul_pos h1 h2]

/-- Group action cocycle law for `hypDoubleAct` on `HypDoubleCover` away from singularities. -/
theorem hypDoubleAct_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : HypDoubleCover)
    (h₂ : cliffNormSq (moebiusDenom (1 : ℝ) g₂ x.2) ≠ 0)
    (h₁ : cliffNormSq (moebiusDenom (1 : ℝ) g₁ (moebiusAct (1 : ℝ) g₂ x.2)) ≠ 0) :
    hypDoubleAct (g₁ * g₂) x = hypDoubleAct g₁ (hypDoubleAct g₂ x) := by
  rw [hypDoubleAct_def, hypDoubleAct_def, hypDoubleAct_def]; dsimp only
  rw [← cliffNormSq_moebiusDenom_mul 1 g₁ g₂ x.2 h₂, ← moebiusAct_mul 1 g₁ g₂ x.2 h₂]
  exact Prod.ext (bool_xor_pos x.1 h₁ h₂) rfl
private lemma div_sign_iff {a D : ℝ} (b : Bool) (hD : D ≠ 0) :
    (if (if 0 < D then b else !b) then 0 < a / D else a / D < 0) ↔
      (if b then 0 < a else a < 0) := by
  cases b <;> rcases lt_or_gt_of_ne hD with hD | hD <;>
    simp [hD, hD.not_gt, div_pos_iff, div_neg_iff]

/-- Exact `SL(2, ℝ)`-invariance of `hypUpperHalfCover` when the denominator norm is nonzero. -/
theorem mem_hypUpperHalfCover_hypDoubleAct_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover) (hden : cliffNormSq (moebiusDenom (1 : ℝ) g x.2) ≠ 0) :
    hypDoubleAct g x ∈ hypUpperHalfCover ↔ x ∈ hypUpperHalfCover := by
  rw [mem_hypUpperHalfCover_iff, mem_hypUpperHalfCover_iff, hypDoubleAct_def]; dsimp only
  rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]; exact div_sign_iff x.1 hden
private lemma kOrbitCycle_eq_tuple (σ t : ℝ) : kOrbitCycle σ t = ⟨1, 0, (t⁻¹ - σ * t) / 2, 1⟩ :=
  rfl

/-- Double-cover properties of hyperbolic `K`-orbits and the disjoint boundary real axes
(Remark 7.1(1), `parabolic1.tex:3912,3921`). -/
theorem hypDoubleCover_kOrbit_and_realAxes (v : ℝ) :
    kOrbitCycle 1 (-v⁻¹) = kOrbitCycle 1 v ∧
    focalLength (kOrbitCycle 1 (-v⁻¹)) = focalLength (kOrbitCycle 1 v) ∧
    (v ≠ 0 → hypDoubleAct (subgroupK (Real.pi / 2)) (true, (0, v)) = (false, (0, -v⁻¹))) ∧
    (0 < v → (true, (0, v)) ∈ hypUpperHalfCover ∧ (false, (0, -v⁻¹)) ∈ hypUpperHalfCover) ∧
    Disjoint {x : HypDoubleCover | x.1 = true ∧ x.2.2 = 0}
      {x : HypDoubleCover | x.1 = false ∧ x.2.2 = 0} := by
  have hcyc : kOrbitCycle 1 (-v⁻¹) = kOrbitCycle 1 v := by
    rw [kOrbitCycle_eq_tuple, kOrbitCycle_eq_tuple]; ext <;> simp; ring
  refine ⟨hcyc, congrArg focalLength hcyc, fun hv => ?_, fun hv => ?_, ?_⟩
  · rw [hypDoubleAct_def]; dsimp only
    have hden : cliffNormSq (moebiusDenom (1 : ℝ) (subgroupK (Real.pi / 2)) (0, v)) = -v ^ 2 := by
      rw [cliffNormSq_moebiusDenom, show (subgroupK (Real.pi / 2)).1 1 0 = -Real.sin (Real.pi / 2)
        from rfl, show (subgroupK (Real.pi / 2)).1 1 1 = Real.cos (Real.pi / 2) from rfl,
        Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [ite_eq_right_iff.mpr fun h => by rw [hden] at h; linarith [sq_pos_of_ne_zero hv]]
    refine Prod.ext rfl (Prod.ext
      (by rw [moebiusAct_subgroupK_fst]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two])
      (by rw [moebiusAct_subgroupK_snd]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
          field_simp [hv]))
  · exact ⟨by simp [mem_hypUpperHalfCover_iff, hv], by simp [mem_hypUpperHalfCover_iff, hv]⟩
  · rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩; rw [h1] at h2; exact Bool.noConfusion h2

end UpperHalfPlaneAndDoubleCover

/-! ### 3. Elliptic and Hyperbolic Cayley Transforms (§8.1, Lemma 8.1) -/

section EllipticAndHyperbolicCayley

private lemma cliffMat2_antiDiag_mul (σ a b : ℝ) :
    !![1, a • e₁ ℝ σ; b • e₁ ℝ σ, 1] * !![1, -(a • e₁ ℝ σ); -(b • e₁ ℝ σ), 1] =
      (1 - a * b * σ) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) :=
  Matrix.ext fun i j => by
    (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]) <;> ring

private lemma cliffMatAct_antiDiag_apply {σ : ℝ}
    (M : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) (p : ℝ × ℝ)
    (a b c d : EPHClifford ℝ σ) (h00 : M 0 0 = a) (h01 : M 0 1 = b)
    (h10 : M 1 0 = c) (h11 : M 1 1 = d) : cliffMatAct M p =
      (cliffE0 ((a * planeVec ℝ σ p + b) * cliffConj (c * planeVec ℝ σ p + d)) /
        cliffNormSq (c * planeVec ℝ σ p + d),
       cliffE1 ((a * planeVec ℝ σ p + b) * cliffConj (c * planeVec ℝ σ p + d)) /
         cliffNormSq (c * planeVec ℝ σ p + d)) := by
  rw [cliffMatAct_eq_div, cliffMatNumer, cliffMatDenom_def, h00, h01, h10, h11]

/-- Elliptic/hyperbolic Cayley matrix `C = [[1, -e₁], [σ e₁, 1]]` in `M₂(Cl(σ))`
(Eq. (8.1), `parabolic1.tex:3963,3968`). -/
def cayleyMat (σ : ℝ) : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ) := !![1, -e₁ ℝ σ; σ • e₁ ℝ σ, 1]
theorem cayleyMat_def (σ : ℝ) : cayleyMat σ = !![1, -e₁ ℝ σ; σ • e₁ ℝ σ, 1] := by rfl

/-- Adjugate/unscaled inverse Cayley matrix `[[1, e₁], [-σ e₁, 1]]` in `M₂(Cl(σ))`. -/
def cayleyInvMat (σ : ℝ) : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ) :=
  !![1, e₁ ℝ σ; -(σ • e₁ ℝ σ), 1]
theorem cayleyInvMat_def (σ : ℝ) : cayleyInvMat σ = !![1, e₁ ℝ σ; -(σ • e₁ ℝ σ), 1] := by rfl

/-- Product identities `C * C̃ = (1 + σ²) • 1 = C̃ * C` (`= 2 • 1` when `σ² = 1`). -/
theorem cayleyMat_mul_cayleyInvMat (σ : ℝ) :
    cayleyMat σ * cayleyInvMat σ = (1 + σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) ∧
    cayleyInvMat σ * cayleyMat σ = (1 + σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) ∧
    (σ ^ 2 = 1 →
      cayleyMat σ * cayleyInvMat σ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) ∧
      cayleyInvMat σ * cayleyMat σ =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ))) := by
  have h1 : cayleyMat σ * cayleyInvMat σ =
      (1 + σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) := by
    simpa [cayleyMat_def, cayleyInvMat_def, add_sq', sq] using cliffMat2_antiDiag_mul σ (-1) σ
  have h2 : cayleyInvMat σ * cayleyMat σ =
      (1 + σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ)) := by
    simpa [cayleyMat_def, cayleyInvMat_def, sq] using cliffMat2_antiDiag_mul σ 1 (-σ)
  exact ⟨h1, h2, fun hσ => ⟨by rw [h1, hσ]; norm_num, by rw [h2, hσ]; norm_num⟩⟩

/-- Denominator `σ e₁ w + 1` of the Cayley point transformation. -/
def cayleyDenom (σ : ℝ) (p : ℝ × ℝ) : EPHClifford ℝ σ := cliffMatDenom (cayleyMat σ) p
theorem cayleyDenom_def (σ : ℝ) (p : ℝ × ℝ) : cayleyDenom σ p = cliffMatDenom (cayleyMat σ) p :=
  by rfl

/-- Point-space Cayley transform `w ↦ (w - e₁) (σ e₁ w + 1)⁻¹` on `ℝ^σ`
(Eq. (8.1), `parabolic1.tex:3968`). -/
noncomputable def cayleyAct (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := cliffMatAct (cayleyMat σ) p
theorem cayleyAct_def (σ : ℝ) (p : ℝ × ℝ) : cayleyAct σ p = cliffMatAct (cayleyMat σ) p := by rfl

/-- Inverse Cayley point transformation `w' ↦ (w' + e₁) (-σ e₁ w' + 1)⁻¹` on `ℝ^σ`. -/
noncomputable def cayleyInvAct (σ : ℝ) (p' : ℝ × ℝ) : ℝ × ℝ := cliffMatAct (cayleyInvMat σ) p'
theorem cayleyInvAct_def (σ : ℝ) (p' : ℝ × ℝ) :
    cayleyInvAct σ p' = cliffMatAct (cayleyInvMat σ) p' := by rfl
theorem cliffNormSq_cayleyDenom {σ : ℝ} (hσ : σ ^ 2 = 1) (p : ℝ × ℝ) :
    cliffNormSq (cayleyDenom σ p) = (p.2 + 1) ^ 2 - σ * p.1 ^ 2 := by
  rw [cayleyDenom_def, cliffMatDenom_def, cayleyMat_def]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp [cliffNormSq_def]
private lemma planeVec_cayley {σ : ℝ} (hσ : σ ^ 2 = 1) (b : Bool) (p : ℝ × ℝ) :
    planeVec ℝ σ (if b then cayleyAct σ p else cayleyInvAct σ p) =
      cliffMatCliff (if b then cayleyMat σ else cayleyInvMat σ) p := by
  cases b <;> [rw [cayleyInvAct_def]; rw [cayleyAct_def]] <;>
    apply planeVec_cliffMatAct_of_re_e01_zero <;>
      (rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
        simp [cliffMatNumer, cliffMatDenom_def, cayleyMat_def, cayleyInvMat_def])

/-- Explicit rational formulas, basepoint `(0, 1) ↦ (0, 0)`, round-trip inversion, and
`(u'² - σ v'²) + σ = 4 σ v / ((v + 1)² - σ u²)` for `cayleyAct` (`σ² = 1`,
Eq. (8.1)). -/
theorem cayleyAct_properties {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∀ p : ℝ × ℝ, cayleyAct σ p = (2 * p.1 / ((p.2 + 1) ^ 2 - σ * p.1 ^ 2),
      (p.2 ^ 2 - σ * p.1 ^ 2 - 1) / ((p.2 + 1) ^ 2 - σ * p.1 ^ 2))) ∧
    (∀ p' : ℝ × ℝ, cayleyInvAct σ p' = (2 * p'.1 / ((1 - p'.2) ^ 2 - σ * p'.1 ^ 2),
      (1 + σ * p'.1 ^ 2 - p'.2 ^ 2) / ((1 - p'.2) ^ 2 - σ * p'.1 ^ 2))) ∧
    cayleyAct σ (0, 1) = (0, 0) ∧ (∀ p : ℝ × ℝ, (p.2 + 1) ^ 2 - σ * p.1 ^ 2 ≠ 0 →
      ((cayleyAct σ p).1 ^ 2 - σ * (cayleyAct σ p).2 ^ 2) + σ =
        4 * σ * p.2 / ((p.2 + 1) ^ 2 - σ * p.1 ^ 2) ∧ cayleyInvAct σ (cayleyAct σ p) = p) ∧
    (∀ p' : ℝ × ℝ, (1 - p'.2) ^ 2 - σ * p'.1 ^ 2 ≠ 0 → cayleyAct σ (cayleyInvAct σ p') = p') := by
  have hact : ∀ p : ℝ × ℝ, cayleyAct σ p = (2 * p.1 / ((p.2 + 1) ^ 2 - σ * p.1 ^ 2),
      (p.2 ^ 2 - σ * p.1 ^ 2 - 1) / ((p.2 + 1) ^ 2 - σ * p.1 ^ 2)) := fun p => by
    rw [cayleyAct_def, cliffMatAct_antiDiag_apply _ p 1 (-e₁ ℝ σ) (σ • e₁ ℝ σ) 1
      (by simp [cayleyMat_def]) (by simp [cayleyMat_def])
      (by simp [cayleyMat_def]) (by simp [cayleyMat_def])]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      exact Prod.ext (by simp [cliffNormSq_def]; ring) (by simp [cliffNormSq_def]; ring)
  have hden_inv : ∀ p' : ℝ × ℝ, cliffNormSq (cliffMatDenom (cayleyInvMat σ) p') =
      (1 - p'.2) ^ 2 - σ * p'.1 ^ 2 := fun p' => by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      (simp [cliffMatDenom_def, cayleyInvMat_def, cliffNormSq_def]; ring)
  have hinv : ∀ p' : ℝ × ℝ, cayleyInvAct σ p' = (2 * p'.1 / ((1 - p'.2) ^ 2 - σ * p'.1 ^ 2),
      (1 + σ * p'.1 ^ 2 - p'.2 ^ 2) / ((1 - p'.2) ^ 2 - σ * p'.1 ^ 2)) := fun p' => by
    rw [cayleyInvAct_def, cliffMatAct_eq_div, hden_inv p']
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      exact Prod.ext (by simp [cliffMatNumer, cliffMatDenom_def, cayleyInvMat_def]; ring)
        (by simp [cliffMatNumer, cliffMatDenom_def, cayleyInvMat_def]; ring)
  refine ⟨hact, hinv, by rw [hact]; norm_num, fun p hD => ⟨?_, ?_⟩, fun p' hD' => ?_⟩
  · rw [hact p]; dsimp only; set D := (p.2 + 1) ^ 2 - σ * p.1 ^ 2
    field_simp [hD]; dsimp only [D]; linear_combination -4 * p.1 ^ 2 * hσ
  · have hm := (cliffMatAct_mul_aux (cayleyInvMat σ) (cayleyMat σ) p
      (by rwa [← cayleyDenom_def, cliffNormSq_cayleyDenom hσ]) (planeVec_cayley hσ true p)).2
    rw [(cayleyMat_mul_cayleyInvMat σ).2.2 hσ |>.2, cliffMatAct_smul two_ne_zero,
      cliffMatAct_one] at hm; exact hm.symm
  · have hm := (cliffMatAct_mul_aux (cayleyMat σ) (cayleyInvMat σ) p' (by rwa [hden_inv p'])
      (planeVec_cayley hσ false p')).2
    rw [(cayleyMat_mul_cayleyInvMat σ).2.2 hσ |>.1, cliffMatAct_smul two_ne_zero,
      cliffMatAct_one] at hm; exact hm.symm

/-- Cayley-conjugated `SL(2, ℝ)` matrix `g_C = (1 / 2) • (C * g * C̃)` in `M₂(Cl(σ))`. -/
noncomputable def cayleyConjSL2 (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ) :=
  (1 / 2 : ℝ) • (cayleyMat σ * sl2ToClifford σ g * cayleyInvMat σ)
theorem cayleyConjSL2_def (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    cayleyConjSL2 σ g = (1 / 2 : ℝ) • (cayleyMat σ * sl2ToClifford σ g * cayleyInvMat σ) := by rfl

/-- Homomorphism and intertwining laws (`g_C (C w) = C (g w)`) for `cayleyConjSL2` (`σ² = 1`). -/
theorem cayleyConjSL2_hom_and_intertwine {σ : ℝ} (hσ : σ ^ 2 = 1) : cayleyConjSL2 σ 1 = 1 ∧
    (∀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cayleyConjSL2 σ (g₁ * g₂) = cayleyConjSL2 σ g₁ * cayleyConjSL2 σ g₂) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cayleyConjSL2 σ g * cayleyMat σ = cayleyMat σ * sl2ToClifford σ g) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p : ℝ × ℝ),
      cliffNormSq (cayleyDenom σ p) ≠ 0 → cliffNormSq (moebiusDenom σ g p) ≠ 0 →
      cliffNormSq (cliffMatDenom (cayleyConjSL2 σ g) (cayleyAct σ p)) *
          cliffNormSq (cayleyDenom σ p) =
        cliffNormSq (cayleyDenom σ (moebiusAct σ g p)) * cliffNormSq (moebiusDenom σ g p) ∧
      cliffMatAct (cayleyConjSL2 σ g) (cayleyAct σ p) = cayleyAct σ (moebiusAct σ g p)) := by
  obtain ⟨hc1, hc2⟩ := (cayleyMat_mul_cayleyInvMat σ).2.2 hσ
  have hone : cayleyConjSL2 σ 1 = 1 := by
    rw [cayleyConjSL2_def, sl2ToClifford_one, mul_one, hc1, smul_smul]; norm_num
  have hmul_C : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cayleyConjSL2 σ g * cayleyMat σ = cayleyMat σ * sl2ToClifford σ g := fun g => by
    rw [cayleyConjSL2_def, smul_mul_assoc, mul_assoc (cayleyMat σ * sl2ToClifford σ g), hc2,
      mul_smul_comm, mul_one, smul_smul]; norm_num
  have hmul : ∀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cayleyConjSL2 σ (g₁ * g₂) = cayleyConjSL2 σ g₁ * cayleyConjSL2 σ g₂ := fun g₁ g₂ => by
    rw [cayleyConjSL2_def, sl2ToClifford_mul, ← mul_assoc (cayleyMat σ), ← hmul_C g₁,
      cayleyConjSL2_def (σ := σ) g₂, mul_smul_comm]; congr 1; simp only [Matrix.mul_assoc]
  refine ⟨hone, hmul, hmul_C, fun g p hc_den hg_den => ?_⟩
  have hL := cliffMatAct_mul_aux (cayleyConjSL2 σ g) (cayleyMat σ) p hc_den
    (planeVec_cayley hσ true p)
  have hg_vec : planeVec ℝ σ (cliffMatAct (sl2ToClifford σ g) p) =
      cliffMatCliff (sl2ToClifford σ g) p := by
    rw [cliffMatAct_sl2ToClifford, planeVec_moebiusAct, cliffMatCliff,
      show cliffMatNumer (sl2ToClifford σ g) p = moebiusNumer σ g p by
        rw [cliffMatNumer, sl2ToClifford_def]; rfl, cliffMatDenom_sl2ToClifford]; rfl
  have hR := cliffMatAct_mul_aux (cayleyMat σ) (sl2ToClifford σ g) p
    (by rwa [cliffMatDenom_sl2ToClifford]) hg_vec
  rw [hmul_C g] at hL
  exact ⟨by simpa [cayleyDenom_def, cayleyAct_def] using hL.1.symm.trans hR.1,
    by simpa [cayleyAct_def] using hL.2.symm.trans hR.2⟩

/-- Upper-left entry `α = ((a + d) + (b - c) i) / 2` of the `SU(1, 1)` image of `g`. -/
noncomputable def su11Alpha (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  (((g.1 0 0 + g.1 1 1 : ℝ) : ℂ) + ((g.1 0 1 - g.1 1 0 : ℝ) : ℂ) * Complex.I) / 2
theorem su11Alpha_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : su11Alpha g =
    (((g.1 0 0 + g.1 1 1 : ℝ) : ℂ) + ((g.1 0 1 - g.1 1 0 : ℝ) : ℂ) * Complex.I) / 2 := by rfl

/-- Upper-right entry `β = ((b + c) + (a - d) i) / 2` of the `SU(1, 1)` image of `g`. -/
noncomputable def su11Beta (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  (((g.1 0 1 + g.1 1 0 : ℝ) : ℂ) + ((g.1 0 0 - g.1 1 1 : ℝ) : ℂ) * Complex.I) / 2
theorem su11Beta_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : su11Beta g =
    (((g.1 0 1 + g.1 1 0 : ℝ) : ℂ) + ((g.1 0 0 - g.1 1 1 : ℝ) : ℂ) * Complex.I) / 2 := by rfl

/-- Complex `2 × 2` realization `[[α, β], [β̄, ᾱ]]` of `SL(2, ℝ)` in `SU(1, 1)`. -/
noncomputable def sl2ToSU11 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![su11Alpha g, su11Beta g; star (su11Beta g), star (su11Alpha g)]
theorem sl2ToSU11_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2ToSU11 g = !![su11Alpha g, su11Beta g; star (su11Beta g), star (su11Alpha g)] := by rfl

/-- Elliptic `g_C` Clifford formula `[[f, h], [-h, f]] / 2` and `SL(2, ℝ) ≅ SU(1, 1)` bridge
(Eq. (8.3), `parabolic1.tex:3999`). -/
theorem cayley_elliptic_su11_bridge :
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      let f := algebraMap ℝ (EPHClifford ℝ (-1)) (g.1 0 0 + g.1 1 1) -
        (g.1 0 1 - g.1 1 0) • (e₁ ℝ (-1) * e₀ ℝ (-1))
      let h := (g.1 0 0 - g.1 1 1) • e₁ ℝ (-1) + (g.1 0 1 + g.1 1 0) • e₀ ℝ (-1)
      cayleyConjSL2 (-1) g = (1 / 2 : ℝ) • !![f, h; -h, f]) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      Complex.normSq (su11Alpha g) - Complex.normSq (su11Beta g) = 1) ∧ sl2ToSU11 1 = 1 ∧
    (∀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      sl2ToSU11 (g₁ * g₂) = sl2ToSU11 g₁ * sl2ToSU11 g₂) ∧ Function.Injective sl2ToSU11 ∧
    (∀ α β : ℂ, Complex.normSq α - Complex.normSq β = 1 →
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        su11Alpha g = α ∧ su11Beta g = β ∧ sl2ToSU11 g = !![α, β; star β, star α]) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p' : ℝ × ℝ),
      let z' : ℂ := (p'.1 : ℂ) + (p'.2 : ℂ) * Complex.I
      cliffNormSq (cliffMatDenom (cayleyConjSL2 (-1) g) p') =
        Complex.normSq (star (su11Beta g) * z' + star (su11Alpha g)) ∧
      (((cliffMatAct (cayleyConjSL2 (-1) g) p').1 : ℂ) +
          ((cliffMatAct (cayleyConjSL2 (-1) g) p').2 : ℂ) * Complex.I =
        (su11Alpha g * z' + su11Beta g) / (star (su11Beta g) * z' + star (su11Alpha g)))) := by
  have hfh : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      let f := algebraMap ℝ (EPHClifford ℝ (-1)) (g.1 0 0 + g.1 1 1) -
        (g.1 0 1 - g.1 1 0) • (e₁ ℝ (-1) * e₀ ℝ (-1))
      let h := (g.1 0 0 - g.1 1 1) • e₁ ℝ (-1) + (g.1 0 1 + g.1 1 0) • e₀ ℝ (-1)
      cayleyConjSL2 (-1) g = (1 / 2 : ℝ) • !![f, h; -h, f] := fun g => by
    rw [cayleyConjSL2_def]; congr 1; exact Matrix.ext fun i j => by
      (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;> simp [cayleyMat_def,
        cayleyInvMat_def, sl2ToClifford_def, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]) <;>
        ring
  refine ⟨hfh, fun g => ?_, ?_, fun g₁ g₂ => ?_, ?_, fun α β hαβ => ?_, fun g p' => ?_⟩
  · have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two g.1]; exact g.prop
    simp only [su11Alpha, su11Beta, Complex.normSq_apply, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; linear_combination hdet
  · exact Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;>
        (apply Complex.ext <;> simp [sl2ToSU11_def, su11Alpha, su11Beta])
  · exact Matrix.ext fun i j => by
      (fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [sl2ToSU11_def, su11Alpha,
        su11Beta, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]) <;> ring
  · intro g₁ g₂ h
    have h0 := congrFun (congrFun h 0) 0; have h1 := congrFun (congrFun h 0) 1
    have hr0 := congrArg Complex.re h0; have hi0 := congrArg Complex.im h0
    have hr1 := congrArg Complex.re h1; have hi1 := congrArg Complex.im h1
    simp [sl2ToSU11_def, su11Alpha, su11Beta] at hr0 hi0 hr1 hi1
    ext i j; fin_cases i <;> fin_cases j <;> (dsimp; linarith)
  · rw [Complex.normSq_apply, Complex.normSq_apply] at hαβ
    let g : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨!![α.re + β.im, β.re + α.im; β.re - α.im, α.re - β.im], by
        rw [Matrix.det_fin_two_of]; linear_combination hαβ⟩
    have hα : su11Alpha g = α := Complex.ext (by simp [su11Alpha, g]) (by simp [su11Alpha, g])
    have hβ : su11Beta g = β := Complex.ext (by simp [su11Beta, g]) (by simp [su11Beta, g])
    exact ⟨g, hα, hβ, by rw [sl2ToSU11_def, hα, hβ]⟩
  · intro z'; set w := star (su11Beta g) * z' + star (su11Alpha g)
    have hden : cliffNormSq (cliffMatDenom (cayleyConjSL2 (-1) g) p') = Complex.normSq w := by
      rw [hfh g]; simp [cliffMatDenom_def, cliffNormSq_def, w, z', su11Alpha, su11Beta,
        Complex.normSq_apply, RCLike.star_def, smul_eq_mul]; ring
    refine ⟨hden, ?_⟩
    rw [cliffMatAct_eq_div, hden]; dsimp only; conv_rhs => rw [div_eq_mul_inv, Complex.inv_def]
    rw [hfh g]; apply Complex.ext <;>
      (simp [cliffMatNumer, cliffMatDenom_def, w, z', su11Alpha, su11Beta,
        RCLike.star_def, smul_eq_mul, div_eq_inv_mul]; ring)

/-- Hyperbolic `g_C = (1/2) C g C̃` formula (Eq. (8.5)), contrasted with
`(1/2) C̃ g C` carrying swapped signs. -/
theorem cayleyConjSL2_hyperbolic_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (let f := algebraMap ℝ (EPHClifford ℝ 1) (g.1 0 0 + g.1 1 1) +
        (g.1 0 1 + g.1 1 0) • (e₁ ℝ 1 * e₀ ℝ 1)
     let h := (g.1 0 0 - g.1 1 1) • e₁ ℝ 1 + (g.1 0 1 - g.1 1 0) • e₀ ℝ 1
     cayleyConjSL2 1 g = (1 / 2 : ℝ) • !![f, h; h, f]) ∧
    (let f_inv := algebraMap ℝ (EPHClifford ℝ 1) (g.1 0 0 + g.1 1 1) -
        (g.1 0 1 + g.1 1 0) • (e₁ ℝ 1 * e₀ ℝ 1)
     let h_inv := (g.1 1 1 - g.1 0 0) • e₁ ℝ 1 + (g.1 0 1 - g.1 1 0) • e₀ ℝ 1
     (1 / 2 : ℝ) • (cayleyInvMat 1 * sl2ToClifford 1 g * cayleyMat 1) =
       (1 / 2 : ℝ) • !![f_inv, h_inv; h_inv, f_inv]) := by
  constructor <;> [rw [cayleyConjSL2_def]; skip] <;> congr 1 <;>
    exact Matrix.ext fun i j => by (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;>
      simp [cayleyMat_def, cayleyInvMat_def, sl2ToClifford_def, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul]) <;> ring

/-- Counterexample witness for the swapped `C`/`C⁻¹` signs in hyperbolic `g_C`. -/
theorem errata_eq_cayley_hyp_counterexample :
    let g := subgroupN (1 : ℝ)
    let f_pr := algebraMap ℝ (EPHClifford ℝ 1) (g.1 0 0 + g.1 1 1) -
      (g.1 0 1 + g.1 1 0) • (e₁ ℝ 1 * e₀ ℝ 1)
    let h_pr := (g.1 1 1 - g.1 0 0) • e₁ ℝ 1 + (g.1 0 1 - g.1 1 0) • e₀ ℝ 1
    let M_pr : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ 1) :=
      (1 / 2 : ℝ) • !![f_pr, h_pr; h_pr, f_pr]
    cayleyConjSL2 1 g ≠ M_pr ∧
    cliffMatAct (cayleyConjSL2 1 g) (cayleyAct 1 (0, 1)) = cayleyAct 1 (moebiusAct 1 g (0, 1)) ∧
    cayleyAct 1 (moebiusAct 1 g (0, 1)) = (2 / 3, -1 / 3) ∧
    cliffMatAct M_pr (cayleyAct 1 (0, 1)) = (2 / 3, 1 / 3) ∧
    cliffMatAct M_pr (cayleyAct 1 (0, 1)) ≠ cayleyAct 1 (moebiusAct 1 g (0, 1)) := by
  intro g f_pr h_pr M_pr
  have hc01 : cayleyAct 1 (0, 1) = (0, 0) := (cayleyAct_properties (one_pow 2)).2.2.1
  have hm_act : cayleyAct 1 (moebiusAct 1 g (0, 1)) = (2 / 3, -1 / 3) := by
    rw [moebiusAct_subgroupN, (cayleyAct_properties (one_pow 2)).1]; norm_num
  have hpr_act : cliffMatAct M_pr (0, 0) = (2 / 3, 1 / 3) := by
    rw [cliffMatAct_eq_div]; refine Prod.ext ?_ ?_ <;> (simp [M_pr, f_pr, h_pr,
      show g.1 0 0 = 1 from rfl, show g.1 0 1 = 1 from rfl, show g.1 1 0 = 0 from rfl,
      show g.1 1 1 = 1 from rfl, cliffMatNumer, cliffMatDenom_def, cliffNormSq_def]; norm_num)
  refine ⟨fun heq => ?_, ((cayleyConjSL2_hom_and_intertwine (one_pow 2)).2.2.2 g (0, 1)
      (by rw [cliffNormSq_cayleyDenom (one_pow 2)]; norm_num)
      (by rw [cliffNormSq_moebiusDenom, show g.1 1 0 = 0 from rfl,
        show g.1 1 1 = 1 from rfl]; norm_num)).2,
    hm_act, by rw [hc01, hpr_act], by rw [hc01, hpr_act, hm_act]; norm_num⟩
  have h00 := congrArg cliffE01 (congrFun (congrFun heq 0) 0)
  rw [(cayleyConjSL2_hyperbolic_eq g).1] at h00
  simp [M_pr, f_pr, show g.1 0 1 = 1 from rfl, show g.1 1 0 = 0 from rfl] at h00; norm_num at h00

/-- Diagonalization of `subgroupK` under elliptic Cayley and `subgroupA'` under hyperbolic
(Eq. (8.4)). -/
theorem cayley_diagonalizations (ϕ τ : ℝ) :
    (let u_neg := algebraMap ℝ (EPHClifford ℝ (-1)) (Real.cos ϕ) -
        Real.sin ϕ • (e₁ ℝ (-1) * e₀ ℝ (-1))
     let u_pos := algebraMap ℝ (EPHClifford ℝ (-1)) (Real.cos ϕ) +
        Real.sin ϕ • (e₁ ℝ (-1) * e₀ ℝ (-1))
     cayleyConjSL2 (-1) (subgroupK ϕ) = !![u_neg, 0; 0, u_neg] ∧
     cayleyConjSL2 (-1) (subgroupK (-ϕ)) = !![u_pos, 0; 0, u_pos]) ∧
    (let w_pos := algebraMap ℝ (EPHClifford ℝ 1) (Real.cosh τ) + Real.sinh τ • (e₁ ℝ 1 * e₀ ℝ 1)
     let w_neg := algebraMap ℝ (EPHClifford ℝ 1) (Real.cosh τ) - Real.sinh τ • (e₁ ℝ 1 * e₀ ℝ 1)
     (1 / 2 : ℝ) • (cayleyInvMat 1 * sl2ToClifford 1 (subgroupA' τ) * cayleyMat 1) =
       !![w_pos, 0; 0, w_pos] ∧ cayleyConjSL2 1 (subgroupA' τ) = !![w_neg, 0; 0, w_neg]) := by
  (refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    [rw [cayley_elliptic_su11_bridge.1 (subgroupK ϕ)];
     rw [cayley_elliptic_su11_bridge.1 (subgroupK (-ϕ))];
     rw [(cayleyConjSL2_hyperbolic_eq (subgroupA' τ)).2];
     rw [(cayleyConjSL2_hyperbolic_eq (subgroupA' τ)).1]]) <;>
    exact Matrix.ext fun i j => by
      (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;> simp [smul_eq_mul]) <;> ring

private lemma cliffMatAct_diag_even {σ c₀ c₁ : ℝ} (hσ : σ ^ 2 = 1) (p : ℝ × ℝ)
    (hc : c₀ ^ 2 - σ * c₁ ^ 2 = 1) :
    let w := algebraMap ℝ (EPHClifford ℝ σ) c₀ + c₁ • (e₁ ℝ σ * e₀ ℝ σ)
    cliffNormSq (cliffMatDenom !![w, 0; 0, w] p) = 1 ∧
    cliffMatAct !![w, 0; 0, w] p =
      ((c₀ ^ 2 + σ * c₁ ^ 2) * p.1 - 2 * σ * c₀ * c₁ * p.2,
       -2 * c₀ * c₁ * p.1 + (c₀ ^ 2 + σ * c₁ ^ 2) * p.2) := by
  intro w; have hd : cliffNormSq (cliffMatDenom !![w, 0; 0, w] p) = 1 := by
    rw [← hc]; simp [w, cliffMatDenom_def, cliffNormSq_def]
  refine ⟨hd, ?_⟩; rw [cliffMatAct_eq_div, hd, div_one, div_one]
  refine Prod.ext ?_ ?_ <;> (rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
    (simp [w, cliffMatNumer, cliffMatDenom_def, smul_eq_mul]; ring))

/-- Lemma 8.1 (Eq. (8.6), Eq. (8.7)): elliptic Cayley
unit-circle / unit-disk correspondence and `SL(2, ℝ)` transitivity. -/
theorem cayley_elliptic_unitDisk_and_transitivity :
    (∀ u : ℝ, lengthFromCenterSq (-1) (-1) (-1) (0, 0) (cayleyAct (-1) (u, 0)) = 1 ∧
      cayleyAct (-1) (u, 0) ≠ (0, 1)) ∧
    (∀ p : ℝ × ℝ, 0 < p.2 → lengthFromCenterSq (-1) (-1) (-1) (0, 0) (cayleyAct (-1) p) < 1) ∧
    (∀ p' : ℝ × ℝ, lengthFromCenterSq (-1) (-1) (-1) (0, 0) p' < 1 →
      0 < (cayleyInvAct (-1) p').2 ∧ cayleyAct (-1) (cayleyInvAct (-1) p') = p') ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p' : ℝ × ℝ), p'.1 ^ 2 + p'.2 ^ 2 ≤ 1 →
      0 < cliffNormSq (cliffMatDenom (cayleyConjSL2 (-1) g) p') ∧
      (p'.1 ^ 2 + p'.2 ^ 2 = 1 → (cliffMatAct (cayleyConjSL2 (-1) g) p').1 ^ 2 +
        (cliffMatAct (cayleyConjSL2 (-1) g) p').2 ^ 2 = 1) ∧
      (p'.1 ^ 2 + p'.2 ^ 2 < 1 → (cliffMatAct (cayleyConjSL2 (-1) g) p').1 ^ 2 +
        (cliffMatAct (cayleyConjSL2 (-1) g) p').2 ^ 2 < 1)) ∧
    (∀ p' : ℝ × ℝ, p'.1 ^ 2 + p'.2 ^ 2 = 1 →
      ∃ ϕ : ℝ, cliffMatAct (cayleyConjSL2 (-1) (subgroupK ϕ)) (0, 1) = p') ∧
    (∀ p' : ℝ × ℝ, p'.1 ^ 2 + p'.2 ^ 2 < 1 → ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffMatAct (cayleyConjSL2 (-1) g) (0, 0) = p') := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hlen : ∀ q : ℝ × ℝ, lengthFromCenterSq (-1) (-1) (-1) (0, 0) q = q.1 ^ 2 + q.2 ^ 2 :=
    fun q => by rw [lengthFromCenterSq_def]; ring
  obtain ⟨hact, hinv, hc01, hnorm, hrt⟩ := cayleyAct_properties hσ
  have hdisk_inv : ∀ p' : ℝ × ℝ, p'.1 ^ 2 + p'.2 ^ 2 < 1 → 0 < (cayleyInvAct (-1) p').2 ∧
      cayleyAct (-1) (cayleyInvAct (-1) p') = p' := fun p' hp' => by
    have hy : p'.2 < 1 := by by_contra hge; nlinarith [sq_nonneg p'.1]
    have hD' : 0 < (1 - p'.2) ^ 2 - (-1) * p'.1 ^ 2 := by
      nlinarith [sq_nonneg p'.1, sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne)]
    exact ⟨by rw [hinv p']; exact div_pos (by linarith) hD', hrt p' hD'.ne'⟩
  refine ⟨fun u => ?_, fun p hp => ?_, fun p' hp' => hdisk_inv p' (by rwa [← hlen]),
    fun g p' hp' => ?_, fun p' hp' => ?_, fun p' hp' => ?_⟩
  · have hD : 0 < (0 + 1 : ℝ) ^ 2 - (-1) * u ^ 2 := by nlinarith [sq_nonneg u]
    have hn := (hnorm (u, 0) hD.ne').1; dsimp only at hn; rw [mul_zero, zero_div] at hn
    rw [hlen]; refine ⟨by linarith, fun hbad => ?_⟩
    have h2 := congrArg Prod.snd ((hact (u, 0)).symm.trans hbad); dsimp at h2
    linarith [(div_eq_one_iff_eq hD.ne').mp h2]
  · have hD : 0 < (p.2 + 1) ^ 2 - (-1) * p.1 ^ 2 := by nlinarith [sq_nonneg p.1]
    rw [hlen]; linarith [(hnorm p hD.ne').1,
      div_neg_of_neg_of_pos (by linarith : 4 * (-1 : ℝ) * p.2 < 0) hD]
  · obtain ⟨hden_eq, hcmp_eq⟩ := cayley_elliptic_su11_bridge.2.2.2.2.2.2 g p'
    have hsu := cayley_elliptic_su11_bridge.2.1 g
    set α := su11Alpha g; set β := su11Beta g; set z' : ℂ := (p'.1 : ℂ) + (p'.2 : ℂ) * Complex.I
    set q' := cliffMatAct (cayleyConjSL2 (-1) g) p'
    have hz_norm : Complex.normSq z' = p'.1 ^ 2 + p'.2 ^ 2 := by
      simp [z', Complex.normSq_apply]; ring
    have hden_pos : 0 < Complex.normSq (star β * z' + star α) := by
      by_contra hle
      have h1 := eq_neg_of_add_eq_zero_right
        (Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg _)))
      have hn1 : Complex.normSq (star α) = Complex.normSq (star β) * Complex.normSq z' := by
        rw [h1, Complex.normSq_neg, Complex.normSq_mul]
      simp only [RCLike.star_def, Complex.normSq_conj] at hn1
      nlinarith [Complex.normSq_nonneg β, hz_norm]
    have hq_norm := congrArg Complex.normSq hcmp_eq
    rw [show Complex.normSq ((q'.1 : ℂ) + (q'.2 : ℂ) * Complex.I) = q'.1 ^ 2 + q'.2 ^ 2 by
      simp [Complex.normSq_apply]; ring, map_div₀] at hq_norm
    have hdiff : (q'.1 ^ 2 + q'.2 ^ 2) - 1 =
        (p'.1 ^ 2 + p'.2 ^ 2 - 1) / Complex.normSq (star β * z' + star α) := by
      rw [hq_norm, div_sub_one hden_pos.ne', show Complex.normSq (α * z' + β) -
          Complex.normSq (star β * z' + star α) =
          (Complex.normSq α - Complex.normSq β) * (Complex.normSq z' - 1) by
        simp [z', Complex.normSq_apply]; ring, hsu, one_mul, hz_norm]
    rw [hden_eq]; exact ⟨hden_pos, fun heq => by rw [heq, sub_self, zero_div] at hdiff; linarith,
      fun hlt => by linarith [div_neg_of_neg_of_pos (by linarith : p'.1 ^ 2 + p'.2 ^ 2 - 1 < 0)
                      hden_pos]⟩
  · have hk_act : ∀ θ : ℝ, cliffMatAct (cayleyConjSL2 (-1) (subgroupK θ)) (0, 1) =
        (-Real.sin (2 * θ), Real.cos (2 * θ)) := fun θ => by
      have hm := (cliffMatAct_diag_even hσ (0, 1) (c₀ := Real.cos θ) (c₁ := -Real.sin θ)
        (by nlinarith [Real.cos_sq_add_sin_sq θ])).2
      rw [(cayley_diagonalizations θ 0).1.1, show algebraMap ℝ (EPHClifford ℝ (-1)) (Real.cos θ) -
        Real.sin θ • (e₁ ℝ (-1) * e₀ ℝ (-1)) = algebraMap ℝ (EPHClifford ℝ (-1)) (Real.cos θ) +
          (-Real.sin θ) • (e₁ ℝ (-1) * e₀ ℝ (-1)) by rw [neg_smul, sub_eq_add_neg], hm,
        Real.sin_two_mul, Real.cos_two_mul]
      exact Prod.ext (by dsimp; ring) (by dsimp; linear_combination -Real.cos_sq_add_sin_sq θ)
    have hy1 : -1 ≤ p'.2 := by nlinarith [sq_nonneg p'.1]
    have hy2 : p'.2 ≤ 1 := by nlinarith [sq_nonneg p'.1]
    let ψ := if 0 ≤ -p'.1 then Real.arccos p'.2 else -Real.arccos p'.2
    have hcos_ψ : Real.cos ψ = p'.2 := by dsimp [ψ]; split_ifs <;> simp [Real.cos_arccos hy1 hy2]
    have hsin_ψ : Real.sin ψ = -p'.1 := by
      have hsq : Real.sin (Real.arccos p'.2) = Real.sqrt (p'.1 ^ 2) := by
        rw [Real.sin_arccos]; congr 1; linarith
      dsimp only [ψ]; split_ifs with h0 <;>
        [rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)];
         rw [Real.sin_neg, hsq, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]]
    exact ⟨ψ / 2, by rw [hk_act (ψ / 2), show 2 * (ψ / 2) = ψ by ring, hsin_ψ, hcos_ψ, neg_neg]⟩
  · obtain ⟨_, hrt'⟩ := hdisk_inv p' hp'
    obtain ⟨g, hg_pos, hg_act⟩ :=
      exists_axb_from_origin_vertical (-1) (one_pow 2) (cayleyInvAct (-1) p') (by linarith)
    exact ⟨g, by rw [← hc01, ((cayleyConjSL2_hom_and_intertwine hσ).2.2.2 g (0, 1)
      (by rw [cliffNormSq_cayleyDenom hσ]; norm_num) hg_pos.ne').2, hg_act, hrt']⟩

private lemma cayleyConjSL2_hyp_branch {ε : ℝ} (hε : ε ^ 2 = 1) {p' : ℝ × ℝ}
    (hp' : p'.1 ^ 2 - p'.2 ^ 2 = -1) (hεv : 0 < ε * p'.2) : ∃ τ : ℝ,
    cliffNormSq (cliffMatDenom (cayleyConjSL2 1 (subgroupA' τ)) (0, ε)) = 1 ∧
    cliffMatAct (cayleyConjSL2 1 (subgroupA' τ)) (0, ε) = p' := by
  have hprod : ε * (p'.2 + p'.1) * (ε * (p'.2 - p'.1)) = 1 := by
    linear_combination -ε ^ 2 * hp' + hε
  have hr_pos : 0 < ε * (p'.2 + p'.1) := by by_contra hle; push Not at hle; nlinarith
  let τ := Real.log (ε * (p'.2 + p'.1)) / 2
  have hexp : Real.exp (2 * τ) = ε * (p'.2 + p'.1) := by
    rw [show 2 * τ = Real.log (ε * (p'.2 + p'.1)) by dsimp [τ]; ring]; exact Real.exp_log hr_pos
  have hexp_neg : Real.exp (-(2 * τ)) = ε * (p'.2 - p'.1) := by
    rw [Real.exp_neg, hexp]; exact inv_eq_of_mul_eq_one_right hprod
  have hm := cliffMatAct_diag_even (one_pow 2) (0, ε) (c₀ := Real.cosh τ) (c₁ := -Real.sinh τ)
    (by nlinarith [Real.cosh_sq_sub_sinh_sq τ])
  dsimp only at hm
  rw [show algebraMap ℝ (EPHClifford ℝ 1) (Real.cosh τ) + (-Real.sinh τ) • (e₁ ℝ 1 * e₀ ℝ 1) =
    algebraMap ℝ (EPHClifford ℝ 1) (Real.cosh τ) - Real.sinh τ • (e₁ ℝ 1 * e₀ ℝ 1) by
      rw [neg_smul, sub_eq_add_neg], ← (cayley_diagonalizations 0 τ).2.2] at hm
  refine ⟨τ, hm.1, hm.2.trans ?_⟩
  rw [show (Real.cosh τ ^ 2 + 1 * (-Real.sinh τ) ^ 2) * 0 - 2 * 1 * Real.cosh τ * (-Real.sinh τ) *
      ε = ε * ((Real.exp (2 * τ) - Real.exp (-(2 * τ))) / 2) by
        rw [← Real.sinh_eq, Real.sinh_two_mul]; ring,
    show -2 * Real.cosh τ * (-Real.sinh τ) * 0 + (Real.cosh τ ^ 2 + 1 * (-Real.sinh τ) ^ 2) *
      ε = ε * ((Real.exp (2 * τ) + Real.exp (-(2 * τ))) / 2) by
        rw [← Real.cosh_eq, Real.cosh_two_mul]; ring, hexp, hexp_neg]
  exact Prod.ext (by dsimp; linear_combination p'.1 * hε) (by dsimp; linear_combination p'.2 * hε)

private lemma cayleyConjSL2_hyp_weylJ :
    cliffNormSq (cliffMatDenom (cayleyConjSL2 1 weylJ) (0, 1)) = -1 ∧
    cliffMatAct (cayleyConjSL2 1 weylJ) (0, 1) = (0, -1) ∧
    planeVec ℝ 1 (cliffMatAct (cayleyConjSL2 1 weylJ) (0, 1)) =
      cliffMatCliff (cayleyConjSL2 1 weylJ) (0, 1) := by
  have hj : cayleyConjSL2 1 weylJ = !![0, e₀ ℝ 1; e₀ ℝ 1, 0] := by
    rw [(cayleyConjSL2_hyperbolic_eq weylJ).1]; exact Matrix.ext fun i j => by
      (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;> simp [smul_eq_mul]) <;>
        norm_num
  have hd : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 weylJ) (0, 1)) = -1 := by
    rw [hj]; simp [cliffMatDenom_def, cliffNormSq_def]
  have hj_act : cliffMatAct (cayleyConjSL2 1 weylJ) (0, 1) = (0, -1) := by
    rw [cliffMatAct_eq_div, hd, hj]
    exact Prod.ext (by simp [cliffMatNumer, cliffMatDenom_def])
      (by simp [cliffMatNumer, cliffMatDenom_def])
  exact ⟨hd, hj_act, by
    apply planeVec_cliffMatAct_of_re_e01_zero <;>
      (rw [hj]; simp [cliffMatNumer, cliffMatDenom_def])⟩

/-- Lemma 8.1 (Eq. (8.8)): hyperbolic Cayley unit-circle correspondence and
global `SL(2, ℝ)` transitivity on `{u'² - v'² = -1}` and `{u'² - v'² ≠ -1}`. -/
theorem cayley_hyperbolic_unitCircle_and_transitivity :
    (∀ u : ℝ, u ^ 2 ≠ 1 → lengthFromCenterSq 1 1 1 (0, 0) (cayleyAct 1 (u, 0)) = -1) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p' : ℝ × ℝ),
      cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) p') ≠ 0 →
      ((cliffMatAct (cayleyConjSL2 1 g) p').1 ^ 2 -
          (cliffMatAct (cayleyConjSL2 1 g) p').2 ^ 2 = -1 ↔ p'.1 ^ 2 - p'.2 ^ 2 = -1)) ∧
    (∀ p' : ℝ × ℝ, p'.1 ^ 2 - p'.2 ^ 2 = -1 → ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) (0, 1)) ≠ 0 ∧
      cliffMatAct (cayleyConjSL2 1 g) (0, 1) = p') ∧
    (∀ p' : ℝ × ℝ, p'.1 ^ 2 - p'.2 ^ 2 ≠ -1 → ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) (0, 0)) ≠ 0 ∧
      cliffMatAct (cayleyConjSL2 1 g) (0, 0) = p') := by
  have hlen : ∀ q : ℝ × ℝ, lengthFromCenterSq 1 1 1 (0, 0) q = q.1 ^ 2 - q.2 ^ 2 :=
    fun q => by rw [lengthFromCenterSq_def]; ring
  obtain ⟨_, _, _, hnorm, _⟩ := cayleyAct_properties (one_pow 2)
  refine ⟨fun u hu => ?_, fun g p' hden => ?_, fun p' hp' => ?_, fun p' hp' => ?_⟩
  · have hD : (0 + 1 : ℝ) ^ 2 - 1 * u ^ 2 ≠ 0 := fun h0 => hu (by linarith)
    have hn := (hnorm (u, 0) hD).1; dsimp only at hn; rw [mul_zero, zero_div] at hn
    rw [hlen]; linarith
  · have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two g.1]; exact g.prop
    set D := cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) p')
    set N := cliffMatNumer (cayleyConjSL2 1 g) p' *
      cliffConj (cliffMatDenom (cayleyConjSL2 1 g) p')
    have hD_eq : D = ((g.1 0 0 + g.1 1 1) / 2 + (g.1 0 0 - g.1 1 1) / 2 * p'.2 -
        (g.1 0 1 - g.1 1 0) / 2 * p'.1) ^ 2 -
        (-((g.1 0 1 + g.1 1 0) / 2) + (g.1 0 1 - g.1 1 0) / 2 * p'.2 -
        (g.1 0 0 - g.1 1 1) / 2 * p'.1) ^ 2 := by
      dsimp only [D]; rw [(cayleyConjSL2_hyperbolic_eq g).1]
      simp [cliffMatDenom_def, cliffNormSq_def, smul_eq_mul]; ring
    have hdiff : ((cliffMatAct (cayleyConjSL2 1 g) p').1 ^ 2 -
        (cliffMatAct (cayleyConjSL2 1 g) p').2 ^ 2 + 1) * D = p'.1 ^ 2 - p'.2 ^ 2 + 1 := by
      rw [cliffMatAct_eq_div]
      change ((cliffE0 N / D) ^ 2 - (cliffE1 N / D) ^ 2 + 1) * D = p'.1 ^ 2 - p'.2 ^ 2 + 1
      have hnum_sq : cliffE0 N ^ 2 - cliffE1 N ^ 2 + D ^ 2 =
          (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (p'.1 ^ 2 - p'.2 ^ 2 + 1) * D := by
        dsimp only [N]; rw [(cayleyConjSL2_hyperbolic_eq g).1, hD_eq]
        simp [cliffMatNumer, cliffMatDenom_def, smul_eq_mul]; ring
      rw [hdet, one_mul] at hnum_sq; field_simp [hden]; linear_combination hnum_sq
    exact ⟨fun h1 => by have : p'.1 ^ 2 - p'.2 ^ 2 + 1 = 0 := by rw [← hdiff, h1]; ring
                        linarith,
      fun h1 => by
        have h0 : ((cliffMatAct (cayleyConjSL2 1 g) p').1 ^ 2 -
            (cliffMatAct (cayleyConjSL2 1 g) p').2 ^ 2 + 1) * D = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hL | hR <;> [linarith; exact absurd hR hden]⟩
  · have hv_ne : p'.2 ≠ 0 := fun hv0 => by rw [hv0] at hp'; nlinarith [sq_nonneg p'.1]
    rcases lt_or_gt_of_ne hv_ne with hvn | hvp
    · obtain ⟨τ, ha_d, ha_a⟩ := cayleyConjSL2_hyp_branch (by norm_num : (-1 : ℝ) ^ 2 = 1) hp'
        (by linarith : 0 < -1 * p'.2)
      obtain ⟨hj_den, hj_act, hj_vec⟩ := cayleyConjSL2_hyp_weylJ
      have hcomp := cliffMatAct_mul_aux (cayleyConjSL2 1 (subgroupA' τ)) (cayleyConjSL2 1 weylJ)
        (0, 1) (by rw [hj_den]; norm_num) hj_vec
      rw [← (cayleyConjSL2_hom_and_intertwine (one_pow 2)).2.1] at hcomp
      exact ⟨subgroupA' τ * weylJ, by rw [hcomp.1, hj_act, ha_d, hj_den]; norm_num,
        by rw [hcomp.2, hj_act, ha_a]⟩
    · obtain ⟨τ, ha_d, ha_a⟩ :=
        cayleyConjSL2_hyp_branch (one_pow 2) hp' (by linarith : 0 < 1 * p'.2)
      exact ⟨subgroupA' τ, by rw [ha_d]; exact one_ne_zero, ha_a⟩
  · set K := 1 + p'.1 ^ 2 - p'.2 ^ 2
    have hK : K ≠ 0 := fun h0 => hp' (by dsimp [K] at h0; linarith)
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, A ^ 2 - B ^ 2 = K⁻¹ := by
      rcases lt_or_gt_of_ne hK with hKn | hKp
      · exact ⟨0, (Real.sqrt (-K))⁻¹, by simp [Real.sq_sqrt (by linarith : 0 ≤ -K)]⟩
      · exact ⟨(Real.sqrt K)⁻¹, 0, by simp [Real.sq_sqrt hKp.le]⟩
    let C := p'.1 * A + p'.2 * B; let D := p'.2 * A + p'.1 * B
    let g : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨!![A + D, B + C; B - C, A - D], by
      rw [Matrix.det_fin_two_of]
      calc (A + D) * (A - D) - (B + C) * (B - C) = K * (A ^ 2 - B ^ 2) := by dsimp [C, D, K]; ring
        _ = 1 := by rw [hAB, mul_inv_cancel₀ hK]⟩
    have hden : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) (0, 0)) = A ^ 2 - B ^ 2 := by
      rw [(cayleyConjSL2_hyperbolic_eq g).1]
      simp [g, cliffMatDenom_def, cliffNormSq_def, smul_eq_mul]; ring
    have hAB_ne : A ^ 2 - B ^ 2 ≠ 0 := by rw [hAB]; exact inv_ne_zero hK
    refine ⟨g, by rw [hden]; exact hAB_ne, ?_⟩
    rw [cliffMatAct_eq_div, hden, (cayleyConjSL2_hyperbolic_eq g).1]
    apply Prod.ext <;>
      · simp [g, cliffMatNumer, cliffMatDenom_def, smul_eq_mul, C, D]
        field_simp [hAB_ne]; ring

/-- Lift of the hyperbolic Cayley transform to `HypDoubleCover`. -/
noncomputable def hypCayleyAct (x : HypDoubleCover) : HypDoubleCover :=
  (if 0 < cliffNormSq (cayleyDenom 1 x.2) then x.1 else !x.1, cayleyAct 1 x.2)
theorem hypCayleyAct_def (x : HypDoubleCover) : hypCayleyAct x =
    (if 0 < cliffNormSq (cayleyDenom 1 x.2) then x.1 else !x.1, cayleyAct 1 x.2) := by rfl

/-- On `HypDoubleCover`, `hypCayleyAct` characterizes `hypConformalDisk` from `hypUpperHalfCover`
away from the light cone `(v + 1)² - u² = 0`. -/
theorem mem_hypConformalDisk_hypCayleyAct_iff (x : HypDoubleCover)
    (hden : cliffNormSq (cayleyDenom 1 x.2) ≠ 0) :
    hypCayleyAct x ∈ hypConformalDisk ↔ x ∈ hypUpperHalfCover := by
  rw [mem_hypConformalDisk_iff, mem_hypUpperHalfCover_iff, hypCayleyAct_def]; dsimp
  have hD_eq := cliffNormSq_cayleyDenom (one_pow 2) x.2
  have hn := ((cayleyAct_properties (one_pow 2)).2.2.2.1 x.2 (by rwa [← hD_eq])).1
  rw [hD_eq] at hden ⊢; set D := (x.2.2 + 1) ^ 2 - 1 * x.2.1 ^ 2
  have hq : (cayleyAct 1 x.2).1 ^ 2 - (cayleyAct 1 x.2).2 ^ 2 = -1 + (4 * x.2.2) / D := by
    linarith
  rw [show (-1 < (cayleyAct 1 x.2).1 ^ 2 - (cayleyAct 1 x.2).2 ^ 2) ↔ 0 < (4 * x.2.2) / D by
        rw [hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      show ((cayleyAct 1 x.2).1 ^ 2 - (cayleyAct 1 x.2).2 ^ 2 < -1) ↔ (4 * x.2.2) / D < 0 by
        rw [hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      div_sign_iff x.1 hden (a := 4 * x.2.2)]
  cases x.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Cayley-conjugated `SL(2, ℝ)` action on `HypDoubleCover` induced by `cayleyConjSL2 1 g`. -/
noncomputable def hypCayleyConjAct (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover) : HypDoubleCover :=
  (if 0 < cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) then x.1 else !x.1,
    cliffMatAct (cayleyConjSL2 1 g) x.2)

theorem hypCayleyConjAct_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : HypDoubleCover) :
    hypCayleyConjAct g x =
      (if 0 < cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) then x.1 else !x.1,
        cliffMatAct (cayleyConjSL2 1 g) x.2) := by rfl

@[simp] theorem hypCayleyConjAct_one (x : HypDoubleCover) : hypCayleyConjAct 1 x = x := by
  rw [hypCayleyConjAct_def, (cayleyConjSL2_hom_and_intertwine (one_pow 2)).1,
    cliffMatDenom_one, cliffNormSq_one, cliffMatAct_one]
  simp

private lemma planeVec_cayleyConjSL2_hyp (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p : ℝ × ℝ) :
    planeVec ℝ 1 (cliffMatAct (cayleyConjSL2 1 g) p) = cliffMatCliff (cayleyConjSL2 1 g) p := by
  apply planeVec_cliffMatAct_of_re_e01_zero <;>
    (rw [(cayleyConjSL2_hyperbolic_eq g).1]
     simp [cliffMatNumer, cliffMatDenom_def, smul_eq_mul])

/-- Exact quadratic-form covariance `(u'² - v'²) + 1 = (u² - v² + 1) / D` for the hyperbolic
Cayley-conjugated `SL(2, ℝ)` action `cayleyConjSL2 1 g`. -/
theorem cayleyConjSL2_hyperbolic_quad_cov (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (p : ℝ × ℝ) (hden : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) p) ≠ 0) :
    ((cliffMatAct (cayleyConjSL2 1 g) p).1 ^ 2 - (cliffMatAct (cayleyConjSL2 1 g) p).2 ^ 2) + 1 =
      (p.1 ^ 2 - p.2 ^ 2 + 1) / cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) p) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]; exact g.prop
  set D := cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) p)
  set N := cliffMatNumer (cayleyConjSL2 1 g) p * cliffConj (cliffMatDenom (cayleyConjSL2 1 g) p)
  have hD_eq : D = ((g.1 0 0 + g.1 1 1) / 2 + (g.1 0 0 - g.1 1 1) / 2 * p.2 -
      (g.1 0 1 - g.1 1 0) / 2 * p.1) ^ 2 -
      (-((g.1 0 1 + g.1 1 0) / 2) + (g.1 0 1 - g.1 1 0) / 2 * p.2 -
      (g.1 0 0 - g.1 1 1) / 2 * p.1) ^ 2 := by
    dsimp only [D]; rw [(cayleyConjSL2_hyperbolic_eq g).1]
    simp [cliffMatDenom_def, cliffNormSq_def, smul_eq_mul]; ring
  rw [cliffMatAct_eq_div]
  change (cliffE0 N / D) ^ 2 - (cliffE1 N / D) ^ 2 + 1 = (p.1 ^ 2 - p.2 ^ 2 + 1) / D
  have hnum_sq : cliffE0 N ^ 2 - cliffE1 N ^ 2 + D ^ 2 =
      (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (p.1 ^ 2 - p.2 ^ 2 + 1) * D := by
    dsimp only [N]; rw [(cayleyConjSL2_hyperbolic_eq g).1, hD_eq]
    simp [cliffMatNumer, cliffMatDenom_def, smul_eq_mul]; ring
  rw [hdet, one_mul] at hnum_sq
  field_simp [hden]
  linear_combination hnum_sq

/-- Group action cocycle law for `hypCayleyConjAct` on `HypDoubleCover` away from singularities. -/
theorem hypCayleyConjAct_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover)
    (h₂ : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g₂) x.2) ≠ 0)
    (h₁ : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g₁)
      (cliffMatAct (cayleyConjSL2 1 g₂) x.2)) ≠ 0) :
    hypCayleyConjAct (g₁ * g₂) x = hypCayleyConjAct g₁ (hypCayleyConjAct g₂ x) := by
  have hm := cliffMatAct_mul_aux (cayleyConjSL2 1 g₁) (cayleyConjSL2 1 g₂) x.2 h₂
    (planeVec_cayleyConjSL2_hyp g₂ x.2)
  rw [← (cayleyConjSL2_hom_and_intertwine (one_pow 2)).2.1] at hm
  rw [hypCayleyConjAct_def, hypCayleyConjAct_def, hypCayleyConjAct_def]; dsimp only
  rw [hm.1, hm.2]
  exact Prod.ext (bool_xor_pos x.1 h₁ h₂) rfl

/-- Intertwining of `hypCayleyConjAct` and `hypDoubleAct` via `hypCayleyAct` on
`HypDoubleCover` away from the light-cone singularities. -/
theorem hypCayleyConjAct_hypCayleyAct (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover)
    (hC : cliffNormSq (cayleyDenom 1 x.2) ≠ 0)
    (hg : cliffNormSq (moebiusDenom 1 g x.2) ≠ 0)
    (hCg : cliffNormSq (cayleyDenom 1 (moebiusAct 1 g x.2)) ≠ 0) :
    hypCayleyConjAct g (hypCayleyAct x) = hypCayleyAct (hypDoubleAct g x) := by
  obtain ⟨hden_eq, hact_eq⟩ := (cayleyConjSL2_hom_and_intertwine (one_pow 2)).2.2.2 g x.2 hC hg
  have hconj : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) (cayleyAct 1 x.2)) ≠ 0 := by
    have hmul_ne : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) (cayleyAct 1 x.2)) *
        cliffNormSq (cayleyDenom 1 x.2) ≠ 0 := by
      rw [hden_eq]; exact mul_ne_zero hCg hg
    exact left_ne_zero_of_mul hmul_ne
  rw [hypCayleyConjAct_def, hypCayleyAct_def, hypCayleyAct_def, hypDoubleAct_def]; dsimp only
  refine Prod.ext ?_ hact_eq
  rw [← bool_xor_pos x.1 hconj hC, ← bool_xor_pos x.1 hCg hg, hden_eq]

/-- Exact conformal `SL(2, ℝ)`-invariance of `hypConformalDisk` under `hypCayleyConjAct`. -/
theorem mem_hypConformalDisk_hypCayleyConjAct_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover)
    (hden : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) ≠ 0) :
    hypCayleyConjAct g x ∈ hypConformalDisk ↔ x ∈ hypConformalDisk := by
  rw [mem_hypConformalDisk_iff, mem_hypConformalDisk_iff, hypCayleyConjAct_def]; dsimp only
  have hq := cayleyConjSL2_hyperbolic_quad_cov g x.2 hden
  rw [show (-1 < (cliffMatAct (cayleyConjSL2 1 g) x.2).1 ^ 2 -
        (cliffMatAct (cayleyConjSL2 1 g) x.2).2 ^ 2) ↔
        0 < (x.2.1 ^ 2 - x.2.2 ^ 2 + 1) /
          cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) by
        rw [← hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      show ((cliffMatAct (cayleyConjSL2 1 g) x.2).1 ^ 2 -
        (cliffMatAct (cayleyConjSL2 1 g) x.2).2 ^ 2 < -1) ↔
        (x.2.1 ^ 2 - x.2.2 ^ 2 + 1) /
          cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) < 0 by
        rw [← hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      div_sign_iff x.1 hden (a := x.2.1 ^ 2 - x.2.2 ^ 2 + 1)]
  cases x.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Exact conformal `SL(2, ℝ)`-invariance of `hypConformalCircle` under `hypCayleyConjAct`. -/
theorem mem_hypConformalCircle_hypCayleyConjAct_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (x : HypDoubleCover)
    (hden : cliffNormSq (cliffMatDenom (cayleyConjSL2 1 g) x.2) ≠ 0) :
    hypCayleyConjAct g x ∈ hypConformalCircle ↔ x ∈ hypConformalCircle := by
  rw [mem_hypConformalCircle_iff, mem_hypConformalCircle_iff, hypCayleyConjAct_def]; dsimp only
  exact cayley_hyperbolic_unitCircle_and_transitivity.2.1 g x.2 hden

end EllipticAndHyperbolicCayley

/-! ### 4. Parabolic Cayley Transforms (§8.2) -/

section ParabolicCayley

/-- Parabolic Cayley matrix `C_{σ_c} = [[1, -e₁], [σ_c e₁, 1]]` (Eq. (8.9)). -/
def parabCayleyMat (σ_c : ℝ) : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ 0) :=
  !![1, -e₁ ℝ 0; σ_c • e₁ ℝ 0, 1]
theorem parabCayleyMat_def (σ_c : ℝ) :
    parabCayleyMat σ_c = !![1, -e₁ ℝ 0; σ_c • e₁ ℝ 0, 1] := by rfl

/-- Exact inverse matrix `C_{σ_c}⁻¹ = [[1, e₁], [-σ_c e₁, 1]]` in `M₂(Cl(0))`. -/
def parabCayleyInvMat (σ_c : ℝ) : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ 0) :=
  !![1, e₁ ℝ 0; -(σ_c • e₁ ℝ 0), 1]
theorem parabCayleyInvMat_def (σ_c : ℝ) :
    parabCayleyInvMat σ_c = !![1, e₁ ℝ 0; -(σ_c • e₁ ℝ 0), 1] := by rfl

/-- Point-space parabolic Cayley transform `P_{σ_c}` on `ℝ^p` via `cliffMatAct` in `Cl(0)`. -/
noncomputable def parabCayleyAct (σ_c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  cliffMatAct (parabCayleyMat σ_c) p
theorem parabCayleyAct_def (σ_c : ℝ) (p : ℝ × ℝ) :
    parabCayleyAct σ_c p = cliffMatAct (parabCayleyMat σ_c) p := by rfl

/-- Inverse parabolic Cayley transform `P_{σ_c}⁻¹` on `ℝ^p` via `cliffMatAct` in `Cl(0)`. -/
noncomputable def parabCayleyInvAct (σ_c : ℝ) (p' : ℝ × ℝ) : ℝ × ℝ :=
  cliffMatAct (parabCayleyInvMat σ_c) p'
theorem parabCayleyInvAct_def (σ_c : ℝ) (p' : ℝ × ℝ) :
    parabCayleyInvAct σ_c p' = cliffMatAct (parabCayleyInvMat σ_c) p' := by rfl
@[simp] theorem parabCayleyAct_apply (σ_c : ℝ) (p : ℝ × ℝ) :
    parabCayleyAct σ_c p = (p.1, p.2 - 1 - σ_c * p.1 ^ 2) := by
  rw [parabCayleyAct_def, cliffMatAct_antiDiag_apply _ p 1 (-e₁ ℝ 0) (σ_c • e₁ ℝ 0) 1
    (by simp [parabCayleyMat_def]) (by simp [parabCayleyMat_def])
    (by simp [parabCayleyMat_def]) (by simp [parabCayleyMat_def])]
  exact Prod.ext (by simp [cliffNormSq_def]) (by simp [cliffNormSq_def]; ring)
@[simp] theorem parabCayleyInvAct_apply (σ_c : ℝ) (p' : ℝ × ℝ) :
    parabCayleyInvAct σ_c p' = (p'.1, p'.2 + 1 + σ_c * p'.1 ^ 2) := by
  rw [parabCayleyInvAct_def, cliffMatAct_antiDiag_apply _ p' 1 (e₁ ℝ 0) (-(σ_c • e₁ ℝ 0)) 1
    (by simp [parabCayleyInvMat_def]) (by simp [parabCayleyInvMat_def])
    (by simp [parabCayleyInvMat_def]) (by simp [parabCayleyInvMat_def])]
  exact Prod.ext (by simp [cliffNormSq_def]) (by simp [cliffNormSq_def]; ring)

/-- Matrix invertibility, unit denominator norm, global polynomial bijection, and downward unit
shift along the `V`-axis for `parabCayleyAct` (Eq. (8.9)). -/
theorem parabCayleyAct_properties (σ_c : ℝ) (p p' : ℝ × ℝ) :
    parabCayleyMat σ_c * parabCayleyInvMat σ_c = 1 ∧
    parabCayleyInvMat σ_c * parabCayleyMat σ_c = 1 ∧
    cliffNormSq (cliffMatDenom (parabCayleyMat σ_c) p) = 1 ∧
    parabCayleyInvAct σ_c (parabCayleyAct σ_c p) = p ∧
    parabCayleyAct σ_c (parabCayleyInvAct σ_c p') = p' ∧
    parabCayleyAct σ_c (0, p.2) = (0, p.2 - 1) :=
  ⟨by simpa [parabCayleyMat_def, parabCayleyInvMat_def] using cliffMat2_antiDiag_mul 0 (-1) σ_c,
   by simpa [parabCayleyMat_def, parabCayleyInvMat_def] using cliffMat2_antiDiag_mul 0 1 (-σ_c),
   by simp [cliffMatDenom_def, parabCayleyMat_def, cliffNormSq_def],
   Prod.ext (by simp) (by simp; ring), Prod.ext (by simp) (by simp; ring), by simp⟩

/-- Lemma 8.2(1) (Eq. (8.10), Eq. (8.11)): parabolic unit disk via
`e`-centre `(0, -σ_c / 2)`. -/
theorem parabCayley_unitDisk_eCenter {σ_c : ℝ} (hσc : σ_c ^ 2 = 1) (p p' : ℝ × ℝ) :
    lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) p' = p'.1 ^ 2 + σ_c * p'.2 ∧
    lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) (parabCayleyAct σ_c p) * (-σ_c) = 1 - p.2 ∧
    (p.2 = 0 ↔ lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) (parabCayleyAct σ_c p) * (-σ_c) = 1) ∧
    (0 < p.2 ↔
      lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) (parabCayleyAct σ_c p) * (-σ_c) < 1) := by
  have hlen : ∀ q : ℝ × ℝ, lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) q = q.1 ^ 2 + σ_c * q.2 :=
    fun q => by rw [lengthFromCenterSq_def]; ring
  have hval : lengthFromCenterSq 0 (-1) 0 (0, -σ_c / 2) (parabCayleyAct σ_c p) * (-σ_c) =
      1 - p.2 := by
    rw [hlen, parabCayleyAct_apply]; dsimp; linear_combination (1 - p.2 + p.1 ^ 2 * σ_c) * hσc
  exact ⟨hlen p', hval, by rw [hval]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
    by rw [hval]; exact ⟨fun h => by linarith, fun h => by linarith⟩⟩

private lemma focalParam_parab_vertical (σ_c y₀ v₀ sign : ℝ) :
    focalParam 0 1 sign (0, y₀) (parabCayleyAct σ_c (0, v₀)) =
      -(v₀ - 1 - y₀) + sign * |v₀ - 1 - y₀| := by
  rw [focalParam_def, parabCayleyAct_apply]; dsimp
  rw [show (1 : ℝ) * (0 - 0) ^ 2 + (v₀ - 1 - σ_c * 0 ^ 2 - y₀) ^ 2 -
      0 * 1 * (v₀ - 1 - σ_c * 0 ^ 2) ^ 2 = (v₀ - 1 - y₀) ^ 2 by ring, Real.sqrt_sq_eq_abs]; ring

/-- Lemma 8.2(2) (Eq. (8.12), Eq. (8.13)): parabolic unit disk via
`h`-focus `(0, -1 - σ_c / 4)`. -/
theorem parabCayley_unitDisk_hFocus :
    (∀ {σ_c : ℝ}, σ_c ^ 2 = 1 → ∀ u : ℝ,
      focalParam 0 1 (-σ_c) (0, -1 - σ_c / 4) (parabCayleyAct σ_c (u, 0)) = -σ_c / 2 ∧
      lengthFromFocusSq 0 1 0 (-σ_c) (0, -1 - σ_c / 4) (parabCayleyAct σ_c (u, 0)) * (-σ_c) = 1) ∧
    (∀ p : ℝ × ℝ,
      0 < p.2 ↔ lengthFromFocusSq 0 1 0 1 (0, -3 / 4) (parabCayleyAct (-1) p) < 1) := by
  refine ⟨fun {σ_c} hσc u => ?_, fun p => ?_⟩
  · have hpf :
        focalParam 0 1 (-σ_c) (0, -1 - σ_c / 4) (parabCayleyAct σ_c (u, 0)) = -σ_c / 2 := by
      rw [focalParam_def, parabCayleyAct_apply]; dsimp
      rw [show 1 * (u - 0) ^ 2 + (0 - 1 - σ_c * u ^ 2 - (-1 - σ_c / 4)) ^ 2 -
            0 * 1 * (0 - 1 - σ_c * u ^ 2) ^ 2 = (u ^ 2 + 1 / 4) ^ 2 by
          linear_combination (1 / 4 - u ^ 2) ^ 2 * hσc, Real.sqrt_sq (by positivity)]; ring
    exact ⟨hpf, by rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero 0 (-σ_c), hpf,
      lengthFromFocusFormula_def]; dsimp; linear_combination hσc⟩
  · rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero 0 1, lengthFromFocusFormula_def,
      focalParam_def, parabCayleyAct_apply]; dsimp
    set A := p.2 - 1 / 4 + p.1 ^ 2; set R := Real.sqrt (p.1 ^ 2 + A ^ 2); set pf := -A + R
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = p.1 ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
    rw [show p.2 - 1 - -1 * p.1 ^ 2 - -3 / 4 = A by dsimp [A]; ring,
      show 1 * (p.1 - 0) ^ 2 + A ^ 2 - 0 * 1 * (p.2 - 1 - -1 * p.1 ^ 2) ^ 2 = p.1 ^ 2 + A ^ 2 by
        ring, one_mul, one_mul]
    have hpf_nn : 0 ≤ pf := by
      by_contra h; push Not at h; dsimp [pf] at h; nlinarith [sq_nonneg p.1]
    rw [show ((1 - 0) * pf ^ 2 - 2 * (-3 / 4) * pf < 1) ↔ pf < 1 / 2 from
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩]
    have hdiff : (A + 1 / 2) ^ 2 - R ^ 2 = p.2 := by rw [hR_sq]; dsimp [A]; ring
    exact ⟨fun hp => by
        have hA : 0 < A + 1 / 2 := by dsimp [A]; nlinarith [sq_nonneg p.1]
        have hR : R < A + 1 / 2 := by by_contra h; push Not at h; nlinarith
        dsimp [pf]; linarith,
      fun hpf => by have hR : R < A + 1 / 2 := by dsimp [pf] at hpf; linarith
                    linarith [show 0 < (A + 1 / 2) ^ 2 - R ^ 2 by nlinarith]⟩

/-- Counterexample for `P_h` (`σ_c = 1`) in the `h`-focus unit-disk inequality. -/
theorem errata_lemma8_2_2_counterexample : (0 : ℝ) < (0, (1 / 4 : ℝ)).2 ∧
    lengthFromFocusSq 0 1 0 (-1) (0, -5 / 4) (parabCayleyAct 1 (0, 1 / 4)) * (-1) = 3 / 2 ∧
    ¬ (lengthFromFocusSq 0 1 0 (-1) (0, -5 / 4) (parabCayleyAct 1 (0, 1 / 4)) * (-1) < 1) ∧
    lengthFromFocusSq 0 1 0 1 (0, -5 / 4) (parabCayleyAct 1 (0, 0)) * (-1) = 0 ∧
    lengthFromFocusSq 0 1 0 1 (0, -5 / 4) (parabCayleyAct 1 (0, 0)) * (-1) ≠ 1 := by
  have h1 : lengthFromFocusSq 0 1 0 (-1) (0, -5 / 4) (parabCayleyAct 1 (0, 1 / 4)) * (-1) =
      3 / 2 := by
    rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero 0 (-1), lengthFromFocusFormula_def,
      focalParam_parab_vertical]; norm_num
  have h2 : lengthFromFocusSq 0 1 0 1 (0, -5 / 4) (parabCayleyAct 1 (0, 0)) * (-1) = 0 := by
    rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero 0 1, lengthFromFocusFormula_def,
      focalParam_parab_vertical]; norm_num
  exact ⟨by norm_num, h1, by rw [h1]; norm_num, h2, by rw [h2]; norm_num⟩

/-- Lemma 8.2(3) (Eq. (8.14), Eq. (8.15)): parabolic unit disk via
`p`-focus `(0, -1)`. -/
theorem parabCayley_unitDisk_pFocus :
    (∀ (sign : ℝ) (p' : ℝ × ℝ), lengthFromFocusSq 0 0 0 sign (0, -1) p' = p'.1 ^ 2 / (p'.2 + 1)) ∧
    (∀ {σ_c u : ℝ}, σ_c ^ 2 = 1 → u ≠ 0 →
      lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct σ_c (u, 0)) * (-σ_c) = 1) ∧
    (∀ p : ℝ × ℝ, 0 < p.2 → lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct (-1) p) < 1) ∧
    (∀ p : ℝ × ℝ, p.2 ≠ p.1 ^ 2 →
      (lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct 1 p) * (-1) < 1 ↔
        p.1 = 0 ∨ p.2 < 0 ∨ p.1 ^ 2 < p.2)) := by
  have hfp : ∀ (sign : ℝ) (p' : ℝ × ℝ),
      lengthFromFocusSq 0 0 0 sign (0, -1) p' = p'.1 ^ 2 / (p'.2 + 1) := fun sign p' => by
    rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def, focalParamParabolic_def]; dsimp
    rw [show (p'.1 - 0) ^ 2 - 0 * p'.2 ^ 2 = p'.1 ^ 2 by ring, show p'.2 - -1 = p'.2 + 1 by ring,
      show (0 - 0) * (p'.1 ^ 2 / (2 * (p'.2 + 1))) ^ 2 - 2 * -1 * (p'.1 ^ 2 / (2 * (p'.2 + 1))) =
        2 * p'.1 ^ 2 / (2 * (p'.2 + 1)) by ring]
    exact mul_div_mul_left (p'.1 ^ 2) (p'.2 + 1) two_ne_zero
  refine ⟨hfp, fun {σ_c u} hσc hu => ?_, fun p hp => ?_, fun p hne => ?_⟩
  · have hσ0 : σ_c ≠ 0 := fun h0 => by rw [h0] at hσc; norm_num at hσc
    rw [hfp, parabCayleyAct_apply]; dsimp
    rw [show (0 : ℝ) - 1 - σ_c * u ^ 2 + 1 = -σ_c * u ^ 2 by ring, div_mul_eq_mul_div,
      div_eq_one_iff_eq (mul_ne_zero (neg_ne_zero.mpr hσ0) (pow_ne_zero 2 hu))]; ring
  · rw [hfp, parabCayleyAct_apply]; dsimp
    rw [show p.2 - 1 - -1 * p.1 ^ 2 + 1 = p.2 + p.1 ^ 2 by ring]
    exact (div_lt_one (by nlinarith [sq_nonneg p.1])).mpr (by linarith)
  · rw [hfp, parabCayleyAct_apply]; dsimp
    rw [show p.2 - 1 - 1 * p.1 ^ 2 + 1 = p.2 - p.1 ^ 2 by ring]
    rcases eq_or_ne p.1 0 with hu0 | hu
    · simp [hu0]
    · have hu_pos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hu
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
      · have hpos' : 0 < p.1 ^ 2 - p.2 := by linarith
        rw [show p.2 - p.1 ^ 2 = -(p.1 ^ 2 - p.2) by ring, div_neg,
          show -(p.1 ^ 2 / (p.1 ^ 2 - p.2)) * (-1) = p.1 ^ 2 / (p.1 ^ 2 - p.2) by ring,
          div_lt_one hpos']
        exact ⟨fun h => Or.inr (Or.inl (by linarith)),
          fun h => by rcases h with hu0 | hv | hv <;> [exact absurd hu0 hu; linarith; linarith]⟩
      · have hval_neg : p.1 ^ 2 / (p.2 - p.1 ^ 2) * (-1) < 0 := by linarith [div_pos hu_pos hpos]
        exact ⟨fun _ => Or.inr (Or.inr (by linarith)), fun _ => by linarith⟩

/-- Counterexample for `P_h` (`σ_c = 1`) in the `p`-focus unit-disk inequality at `(2, 1)`. -/
theorem errata_lemma8_2_3_counterexample : (0 : ℝ) < (2, (1 : ℝ)).2 ∧
    lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct 1 (2, 1)) * (-1) = 4 / 3 ∧
    ¬ (lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct 1 (2, 1)) * (-1) < 1) := by
  have hval : lengthFromFocusSq 0 0 0 1 (0, -1) (parabCayleyAct 1 (2, 1)) * (-1) = 4 / 3 := by
    rw [parabCayley_unitDisk_pFocus.1, parabCayleyAct_apply]; norm_num
  exact ⟨by norm_num, hval, by rw [hval]; norm_num⟩

/-- Uniform `l_{c_σ}² * (-σ) = 1` description of elliptic and hyperbolic unit circles. -/
theorem unitCircle_uniform_lengthFromCenterSq (p' : ℝ × ℝ) :
    (∀ {σ : ℝ}, σ ^ 2 = 1 →
      (lengthFromCenterSq σ σ σ (0, 0) p' * (-σ) = 1 ↔ (p'.1 ^ 2 - σ * p'.2 ^ 2) * (-σ) = 1)) ∧
    (lengthFromCenterSq (-1) (-1) (-1) (0, 0) p' * (-(-1)) = 1 ↔ p'.1 ^ 2 + p'.2 ^ 2 = 1) ∧
    (lengthFromCenterSq 1 1 1 (0, 0) p' * (-1) = 1 ↔ p'.1 ^ 2 - p'.2 ^ 2 = -1) := by
  simp only [lengthFromCenterSq_def]
  exact ⟨fun _ => ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Cycle `⟨σ_c, 0, -1 / 2, 1 - v₀⟩` of the `P_{σ_c}` image of the `N`-orbit `{v = v₀}`. -/
noncomputable def parabNOrbitCycle (σ_c v₀ : ℝ) : CycleCoeffs ℝ := ⟨σ_c, 0, -1 / 2, 1 - v₀⟩
theorem parabNOrbitCycle_def (σ_c v₀ : ℝ) :
    parabNOrbitCycle σ_c v₀ = ⟨σ_c, 0, -1 / 2, 1 - v₀⟩ := by rfl

/-- Lemma 8.3: concentric `N`-orbits under `P_{σ_c}` with
`e`-centres `(0, 1 / 2)` (`P_e`), `(0, ∞)` (`k = 0` lines in `P_p`), and `(0, -1 / 2)` (`P_h`). -/
theorem parabCayley_nOrbits_concentric (σ_c v₀ u : ℝ) :
    cycleQuadric 0 (parabNOrbitCycle σ_c v₀)
        (parabCayleyAct σ_c (moebiusAct 0 (subgroupN u) (0, v₀))) = 0 ∧
    cycleCenter (-1) (parabNOrbitCycle (-1) v₀) = (0, 1 / 2) ∧
    (parabNOrbitCycle 0 v₀).k = 0 ∧ cycleCenter (-1) (parabNOrbitCycle 1 v₀) = (0, -1 / 2) :=
  ⟨by rw [moebiusAct_subgroupN, parabCayleyAct_apply, cycleQuadric_def, parabNOrbitCycle_def]
      ring,
   by rw [cycleCenter_def, parabNOrbitCycle_def]; norm_num, rfl,
   by rw [cycleCenter_def, parabNOrbitCycle_def]; norm_num⟩

/-- Lemma 8.4: `N'`-orbits in `P_{σ_c}` lie on parabolas
`⟨v₀ / u₀² - σ_c, 0, 1 / 2, -1⟩` with constant `l_{f_p}`-length² `u₀² / (v₀ - σ_c * u₀²)`. -/
theorem parabCayley_nPrimeOrbits_pFocus_equidistant (σ_c : ℝ) {u₀ v₀ ν : ℝ} (hu₀ : u₀ ≠ 0)
    (hden : 1 - ν * u₀ ≠ 0) :
    let q := parabCayleyAct σ_c (moebiusAct 0 (subgroupN' ν) (u₀, v₀))
    q = (u₀ / (1 - ν * u₀), v₀ / (1 - ν * u₀) ^ 2 - 1 - σ_c * (u₀ / (1 - ν * u₀)) ^ 2) ∧
    cycleQuadric 0 ⟨v₀ / u₀ ^ 2 - σ_c, 0, 1 / 2, -1⟩ q = 0 ∧
    (v₀ - σ_c * u₀ ^ 2 ≠ 0 →
      lengthFromFocusSq 0 0 0 1 (0, -1) q = u₀ ^ 2 / (v₀ - σ_c * u₀ ^ 2)) := by
  intro q; set D := 1 - ν * u₀
  have hD_moeb : ((subgroupN' ν).1 1 0 * u₀ + (subgroupN' ν).1 1 1) ^ 2 -
      0 * ((subgroupN' ν).1 1 0 * v₀) ^ 2 = D ^ 2 := by
    rw [show (subgroupN' ν).1 1 0 = -ν from rfl, show (subgroupN' ν).1 1 1 = 1 from rfl]; ring
  have hq : q = (u₀ / D, v₀ / D ^ 2 - 1 - σ_c * (u₀ / D) ^ 2) := by
    dsimp [q]; rw [show moebiusAct 0 (subgroupN' ν) (u₀, v₀) = (u₀ / D, v₀ / D ^ 2) from
      Prod.ext (by rw [moebiusAct_fst, hD_moeb, show (subgroupN' ν).1 0 0 = 1 from rfl,
          show (subgroupN' ν).1 0 1 = 0 from rfl, show (subgroupN' ν).1 1 0 = -ν from rfl,
          show (subgroupN' ν).1 1 1 = 1 from rfl]; field_simp [hden]; dsimp [D]; ring)
        (by rw [moebiusAct_snd, hD_moeb]), parabCayleyAct_apply]
  refine ⟨hq, by rw [hq, cycleQuadric_def]; dsimp; field_simp [hu₀, hden]; ring, fun _ => ?_⟩
  rw [parabCayley_unitDisk_pFocus.1, hq]; dsimp; field_simp [hden]; ring

/-- Degeneracy and invertibility of Cayley candidate matrices `[[1, e₁], [± σ e₁, 1]]`
(Remark 8.2). -/
theorem cayleyCandidate_mul_conj (σ sign : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ) := !![1, e₁ ℝ σ; (sign * σ) • e₁ ℝ σ, 1]
    let M_adj : Matrix (Fin 2) (Fin 2) (EPHClifford ℝ σ) :=
      !![1, -e₁ ℝ σ; -((sign * σ) • e₁ ℝ σ), 1]
    M * M_adj = (1 - sign * σ ^ 2) • 1 ∧ M_adj * M = (1 - sign * σ ^ 2) • 1 := by
  intro M M_adj
  exact ⟨by simpa [M, M_adj, sq, mul_assoc] using cliffMat2_antiDiag_mul σ 1 (sign * σ),
    by simpa [M, M_adj, sq, mul_assoc] using cliffMat2_antiDiag_mul σ (-1) (-(sign * σ))⟩

end ParabolicCayley

end Papers.arxiv_math_0512416
