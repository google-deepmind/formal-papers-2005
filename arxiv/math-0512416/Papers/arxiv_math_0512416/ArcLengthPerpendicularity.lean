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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_math_0512416.MetricsConformality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Vertical Parabolic Conformality and Invariant Arc-Length

This module formalizes the second half of §5.2 and the directional focal-length
factor of §6.2 of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of
Invariants* (`arXiv:math/0512416`) in Lean under standard Lean axioms (the §5.3 perpendicularity
and cycle-orthogonality results live in `Papers.arxiv_math_0512416.Perpendicularity`):

1. **Focal conformality boundary cases, vertical parabolic conformality, and directional factor**:
   failure of `IsSL2ConformalSq` for `lengthFromFocusSq 0 1 (-1) 1`
   (`errata_prop5_13_3_counterexample`) and negative radicand for `σ * σ_r = 1`, vertical-ray
   parabolic focal conformality as `v' → +∞` (`parabolicFocalConformality_vertical`), and the
   directional `t → 0` focal-length factors (`directionalFocalLengthFactor_parabolic`,
   `directionalFocalLengthFactor_nonparabolic`, `errata_eq_focal_length_factor_counterexample`).
2. **Möbius-invariant curve length (`ephLineElement`, `arcLengthEPH`)**: explicit three-step proof
   via `fixSubgroupMat` and the `ax + b` group (`subgroupA`, `subgroupN`), general pointwise and
   curve-integral `SL(2, ℝ)`-invariance, and invariance along zero-`σ_c`-radius parabolic arcs
   (`parabolaArc`, `arcLengthEPH_parabolaArc_moebiusAct`).

## Main declarations

- `Papers.arxiv_math_0512416.focalParam_radicand_neg_of_mul_eq_one`,
  `Papers.arxiv_math_0512416.IsRealFocalConformalAt`,
  `Papers.arxiv_math_0512416.IsSL2RealFocalConformal`,
  `Papers.arxiv_math_0512416.no_real_focalCycle_of_mul_eq_one`,
  `Papers.arxiv_math_0512416.not_isSL2RealFocalConformal_of_mul_eq_one`,
  `Papers.arxiv_math_0512416.isSL2RealFocalConformal_iff`,
  `Papers.arxiv_math_0512416.complexSqrt`, `Papers.arxiv_math_0512416.focalParamC`,
  `Papers.arxiv_math_0512416.lengthFromFocusSqC`,
  `Papers.arxiv_math_0512416.isSL2ComplexFocalConformal_of_mul_eq_one`,
  `Papers.arxiv_math_0512416.remark5_5_parabolic_unit_cycles`,
  `Papers.arxiv_math_0512416.parabolicFocalConformality_vertical`,
  `Papers.arxiv_math_0512416.directionalFocalLengthFactor_parabolic`,
  `Papers.arxiv_math_0512416.directionalFocalLengthFactor_nonparabolic`.
- `Papers.arxiv_math_0512416.ephLineElement`, `Papers.arxiv_math_0512416.arcLengthEPH`,
  `Papers.arxiv_math_0512416.arcLengthEPH_moebiusAct`,
  `Papers.arxiv_math_0512416.parabolaArc`,
  `Papers.arxiv_math_0512416.arcLengthEPH_parabolaArc_moebiusAct`.

## Source correspondence

- `parabolic1.tex`, §5.2 and §6.2.

## Formalization notes

See `README.md#formalization-notes` for documented discrepancies and Lean counterexamples:
`errata_prop5_13_3_counterexample` and `errata_eq_focal_length_factor_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Vertical Parabolic Conformality and Directional Focal Factors (§5.2 & §6.2) -/

section FocalConformalityAndFactors

private lemma sqrt_abs_ratio_tendsto {α : Type*} {l : Filter α} {num den : α → ℝ} {κ : ℝ}
    (hlim : Filter.Tendsto (fun x => num x / den x) l (nhds κ)) (hκ : 0 ≤ κ)
    (hden : ∀ᶠ x in l, den x ≠ 0) :
    Filter.Tendsto (fun x => Real.sqrt |num x| / Real.sqrt |den x|) l (nhds (Real.sqrt κ)) := by
  have h1 := hlim.abs.sqrt; rw [abs_of_nonneg hκ] at h1
  refine h1.congr' ?_; filter_upwards [hden] with x _; rw [abs_div, Real.sqrt_div (abs_nonneg _)]

private lemma tendsto_moebiusAct_line_and_slopes (σ : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y w : ℝ × ℝ)
    (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    Filter.Tendsto (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1)
        (nhdsWithin 0 {0}ᶜ) (nhds (moebiusAct σ g y).1) ∧
      Filter.Tendsto (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2)
        (nhdsWithin 0 {0}ᶜ) (nhds (moebiusAct σ g y).2) ∧
      Filter.Tendsto (fun t : ℝ => ((moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1 -
        (moebiusAct σ g y).1) / t) (nhdsWithin 0 {0}ᶜ) (nhds (moebiusDerivVec σ g y w).1) ∧
      Filter.Tendsto (fun t : ℝ => ((moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2 -
        (moebiusAct σ g y).2) / t) (nhdsWithin 0 {0}ᶜ) (nhds (moebiusDerivVec σ g y w).2) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_moebiusAct_line σ g y w hden
  have hy0 : (y.1 + (0 : ℝ) * w.1, y.2 + (0 : ℝ) * w.2) = y := by ext <;> simp
  have hsl : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' 0 →
      Filter.Tendsto (fun t : ℝ => (f t - f 0) / t) (nhdsWithin 0 {0}ᶜ) (nhds f') := fun h => by
    convert hasDerivAt_iff_tendsto_slope_zero.mp h using 1; funext t; simp [div_eq_inv_mul]
  exact ⟨by simpa [hy0] using hd1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    by simpa [hy0] using hd2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    by have h := hsl hd1; rwa [hy0] at h, by have h := hsl hd2; rwa [hy0] at h⟩

/-- When `σ * σ_r = 1` (Proposition 5.1(3), `parabolic1.tex:3153–3155`), the radicand of
`focalParam` at `y = (0, 1)` along `y + t • w` tends to `-1` as `t → 0` and is eventually strictly
negative. -/
theorem focalParam_radicand_neg_of_mul_eq_one {σ σ_r : ℝ} (hσσr : σ * σ_r = 1) (w : ℝ × ℝ) :
    let rad : ℝ → ℝ := fun t =>
      σ_r * ((0 + t * w.1) - 0) ^ 2 + ((1 + t * w.2) - 1) ^ 2 - σ * σ_r * (1 + t * w.2) ^ 2
    Filter.Tendsto rad (nhdsWithin 0 {0}ᶜ) (nhds (-1)) ∧
      ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, rad t < 0 := by
  intro rad; have hcont : Continuous rad := by simp only [rad]; fun_prop
  have hlim : Filter.Tendsto rad (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
    convert (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds using 2
    simp only [rad, hσσr]; ring
  exact ⟨hlim, hlim.eventually ((isOpen_gt' (0 : ℝ)).mem_nhds (by norm_num))⟩

/-- Real-domain focal conformality of `lengthFromFocusSq σ σ_r σ_c sign` at `(g, y)`:
requires existence of a direction `w` along which the real focal cycle exists near `t = 0`
(`0 ≤ focalRad` at both `y` and `moebiusAct σ g y`) and `lengthFromFocusSq ≠ 0`, and that
the ratio tends to a common `κ > 0` for all such directions. -/
def IsRealFocalConformalAt (σ σ_r σ_c sign : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ) : Prop :=
  (∃ w : ℝ × ℝ,
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      0 ≤ focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2)) ∧
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      0 ≤ focalRad σ σ_r (moebiusAct σ g y)
        (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2))) ∧
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0)) ∧
  ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℝ × ℝ,
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      0 ≤ focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2)) →
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      0 ≤ focalRad σ σ_r (moebiusAct σ g y)
        (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2))) →
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) →
    Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq σ σ_r σ_c sign (moebiusAct σ g y)
        (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) /
      lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2))
      (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds κ)

theorem isRealFocalConformalAt_def (σ σ_r σ_c sign : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ) :
    IsRealFocalConformalAt σ σ_r σ_c sign g y ↔
      (∃ w : ℝ × ℝ,
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          0 ≤ focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2)) ∧
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          0 ≤ focalRad σ σ_r (moebiusAct σ g y)
            (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2))) ∧
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0)) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℝ × ℝ,
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          0 ≤ focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2)) →
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          0 ≤ focalRad σ σ_r (moebiusAct σ g y)
            (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2))) →
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) →
        Filter.Tendsto (fun t : ℝ =>
          lengthFromFocusSq σ σ_r σ_c sign (moebiusAct σ g y)
            (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) /
          lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2))
          (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds κ) := by exact Iff.rfl

/-- Real-domain `SL(2, ℝ)`-conformality of `lengthFromFocusSq σ σ_r σ_c sign` on
`{y | 0 < y.2}`. -/
def IsSL2RealFocalConformal (σ σ_r σ_c sign : ℝ) : Prop :=
  ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ),
    0 < y.2 → 0 < cliffNormSq (moebiusDenom σ g y) →
    IsRealFocalConformalAt σ σ_r σ_c sign g y

theorem isSL2RealFocalConformal_def (σ σ_r σ_c sign : ℝ) :
    IsSL2RealFocalConformal σ σ_r σ_c sign ↔
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ),
        0 < y.2 → 0 < cliffNormSq (moebiusDenom σ g y) →
        IsRealFocalConformalAt σ σ_r σ_c sign g y := by exact Iff.rfl

private lemma tendsto_focalRad_of_mul_eq {σ σ_r c : ℝ} (hσσr : σ * σ_r = c)
    (p : ℝ × ℝ) (q : ℝ → ℝ × ℝ)
    (hq1 : Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1))
    (hq2 : Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2)) :
    Filter.Tendsto (fun t => focalRad σ σ_r p (q t))
      (nhdsWithin 0 {0}ᶜ) (nhds (-c * p.2 ^ 2)) := by
  simp_rw [focalRad_def]
  convert ((((hq1.sub (tendsto_const_nhds (x := p.1))).pow 2).const_mul σ_r).add
    ((hq2.sub (tendsto_const_nhds (x := p.2))).pow 2)).sub
    ((hq2.pow 2).const_mul (σ * σ_r)) using 2
  rw [hσσr]; ring

/-- When `σ * σ_r = 1` and `σ_r² = 1`, for every upper-half-plane point `y` (`0 < y.2`) and
every direction `w`, `focalRad σ σ_r y (y + t • w)` is eventually strictly negative near `t = 0`,
and no real parameter `p : ℝ` solves the defining focal quadratic of Lemma 5.3(2). -/
theorem no_real_focalCycle_of_mul_eq_one {σ σ_r : ℝ} (hσσr : σ * σ_r = 1) (hσr : σ_r ^ 2 = 1)
    {y : ℝ × ℝ} (hy : 0 < y.2) (w : ℝ × ℝ) :
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2) < 0) ∧
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      let y' := (y.1 + t * w.1, y.2 + t * w.2)
      ¬ ∃ p : ℝ, σ_r * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0) := by
  have hcont : Continuous (fun t : ℝ => focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2)) := by
    simp only [focalRad_def]; fun_prop
  have hlim : Filter.Tendsto (fun t : ℝ => focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(y.2 ^ 2))) := by
    convert (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds using 2
    simp only [focalRad_def, hσσr]; ring
  have hneg : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2) < 0 :=
    hlim.eventually (gt_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hy)))
  refine ⟨hneg, hneg.mono fun t ht ⟨p, hp⟩ => ?_⟩
  dsimp only at hp
  have hid : (p + σ_r * ((y.2 + t * w.2) - y.2)) ^ 2 -
      focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2) =
      σ_r * (σ_r * p ^ 2 + 2 * ((y.2 + t * w.2) - y.2) * p -
        (((y.1 + t * w.1) - y.1) ^ 2 - σ * (y.2 + t * w.2) ^ 2)) := by
    rw [focalRad_def]; dsimp only
    linear_combination (((y.2 + t * w.2) - y.2) ^ 2 - p ^ 2) * hσr
  have h0 : (p + σ_r * ((y.2 + t * w.2) - y.2)) ^ 2 -
      focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2) = 0 := by rw [hid, hp, mul_zero]
  nlinarith [sq_nonneg (p + σ_r * ((y.2 + t * w.2) - y.2))]

/-- When `σ * σ_r = 1` and `σ_r² = 1`, `IsSL2RealFocalConformal` fails cleanly due to
real-domain non-existence of the focal cycle near `y` (never evaluating `Real.sqrt` on negative
radicands). -/
theorem not_isSL2RealFocalConformal_of_mul_eq_one {σ σ_r σ_c sign : ℝ}
    (hσσr : σ * σ_r = 1) (hσr : σ_r ^ 2 = 1) :
    ¬ IsSL2RealFocalConformal σ σ_r σ_c sign := by
  intro hconf
  have hD1 : 0 < cliffNormSq (moebiusDenom σ 1 (0, 1)) := by
    rw [cliffNormSq_moebiusDenom]; simp
  obtain ⟨⟨w, hw_rad, _, _⟩, _⟩ := hconf 1 (0, 1) one_pos hD1
  obtain ⟨t, hnn, hneg⟩ :=
    (hw_rad.and (no_real_focalCycle_of_mul_eq_one hσσr hσr (y := (0, 1)) one_pos w).1).exists
  exact not_le_of_gt hneg hnn

/-- Proposition 5.1(3) over the real focal domain across all `σ ∈ {-1, 0, 1}`, `σ_r² = 1`,
`sign² = 1`, and `σ_c : ℝ`:
`IsSL2RealFocalConformal σ σ_r σ_c sign ↔ σ * σ_r = -1 ∧ (σ_c ≠ 3 * σ_r ∨ sign = 1)`. -/
theorem isSL2RealFocalConformal_iff {σ σ_r σ_c sign : ℝ}
    (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1) (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1) :
    IsSL2RealFocalConformal σ σ_r σ_c sign ↔
      σ * σ_r = -1 ∧ (σ_c ≠ 3 * σ_r ∨ sign = 1) := by
  have hcongr_mul : ∀ {g : Matrix.SpecialLinearGroup (Fin 2) ℝ} {y : ℝ × ℝ},
      σ * σ_r = -1 → 0 < y.2 → 0 < cliffNormSq (moebiusDenom σ g y) →
      (IsConformalSqAt σ (lengthFromFocusSq σ σ_r σ_c sign) g y ↔
        IsRealFocalConformalAt σ σ_r σ_c sign g y) := by
    intro g y hσσr hy hD
    have hgy2_pos : 0 < (moebiusAct σ g y).2 := by
      rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]; exact div_pos hy hD
    have hrad_y : ∀ w : ℝ × ℝ, ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        0 ≤ focalRad σ σ_r y (y.1 + t * w.1, y.2 + t * w.2) := fun w => by
      have hcont1 : Filter.Tendsto (fun t : ℝ => y.1 + t * w.1) (nhdsWithin 0 {0}ᶜ) (nhds y.1) :=
        by simpa using ((by fun_prop : Continuous fun t : ℝ => y.1 + t * w.1).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hcont2 : Filter.Tendsto (fun t : ℝ => y.2 + t * w.2) (nhdsWithin 0 {0}ᶜ) (nhds y.2) :=
        by simpa using ((by fun_prop : Continuous fun t : ℝ => y.2 + t * w.2).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim := tendsto_focalRad_of_mul_eq hσσr y
        (fun t => (y.1 + t * w.1, y.2 + t * w.2)) hcont1 hcont2
      rw [show -(-1 : ℝ) * y.2 ^ 2 = y.2 ^ 2 by ring] at hlim
      exact (hlim.eventually (lt_mem_nhds (sq_pos_of_pos hy))).mono fun _ => le_of_lt
    have hrad_gy : ∀ w : ℝ × ℝ, ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        0 ≤ focalRad σ σ_r (moebiusAct σ g y)
          (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) := fun w => by
      obtain ⟨hgu, hgv, _, _⟩ := tendsto_moebiusAct_line_and_slopes σ g y w hD.ne'
      have hlim := tendsto_focalRad_of_mul_eq hσσr (moebiusAct σ g y)
        (fun t => moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) hgu hgv
      rw [show -(-1 : ℝ) * (moebiusAct σ g y).2 ^ 2 = (moebiusAct σ g y).2 ^ 2 by ring] at hlim
      exact (hlim.eventually (lt_mem_nhds (sq_pos_of_pos hgy2_pos))).mono fun _ => le_of_lt
    rw [isConformalSqAt_def, isRealFocalConformalAt_def]
    constructor
    · rintro ⟨⟨w₀, hw₀⟩, κ, hκ_pos, hκ⟩
      exact ⟨⟨w₀, hrad_y w₀, hrad_gy w₀, hw₀⟩, κ, hκ_pos, fun w _ _ hw => hκ w hw⟩
    · rintro ⟨⟨w₀, _, _, hw₀⟩, κ, hκ_pos, hκ⟩
      exact ⟨⟨w₀, hw₀⟩, κ, hκ_pos, fun w hw => hκ w (hrad_y w) (hrad_gy w) hw⟩
  constructor
  · intro hconf
    have hσσr : σ * σ_r = -1 := by
      rcases hσ with rfl | rfl | rfl
      · rcases sq_eq_one_iff.mp hσr with rfl | rfl
        · norm_num
        · exact absurd hconf (not_isSL2RealFocalConformal_of_mul_eq_one (by norm_num) hσr)
      · exfalso
        rcases sq_eq_one_iff.mp hσr with rfl | rfl
        · have hrad_nn : ∀ (p q : ℝ × ℝ), 0 ≤ focalRad 0 1 p q := fun p q => by
            rw [focalRad_def]; simp only [zero_mul, sub_zero, one_mul]; positivity
          have hconf_sq : IsSL2ConformalSq 0 (lengthFromFocusSq 0 1 σ_c sign) := by
            rw [isSL2ConformalSq_def]
            intro g' y' hy' hD'
            rw [isConformalSqAt_def]
            obtain ⟨⟨w₀, _, _, hw₀⟩, κ, hκ_pos, hκ⟩ := hconf g' y' hy' hD'
            exact ⟨⟨w₀, hw₀⟩, κ, hκ_pos, fun w hw =>
              hκ w (Filter.Eventually.of_forall fun _ => hrad_nn _ _)
                (Filter.Eventually.of_forall fun _ => hrad_nn _ _) hw⟩
          exact not_isSL2ConformalSq_lengthFromFocusSq_parabolic (one_pow 2) hsign hconf_sq
        · let g := subgroupN' (-1 : ℝ)
          have hD : 0 < cliffNormSq (moebiusDenom 0 g (0, 1)) :=
            (moebiusAct_subgroupN'_fix_vertical (-1 : ℝ) (1 : ℝ)).1.symm ▸ one_pos
          have hgy : moebiusAct 0 g (0, 1) = (0, 1) :=
            (moebiusAct_subgroupN'_fix_vertical (-1 : ℝ) (1 : ℝ)).2
          obtain ⟨_, κ, hκ_pos, hκ⟩ := hconf g (0, 1) one_pos hD
          let w : ℝ × ℝ := (1, 1)
          have hgt_eq : ∀ {t : ℝ}, t + 1 ≠ 0 →
              moebiusAct 0 g (0 + t * w.1, 1 + t * w.2) =
                (t / (t + 1), (1 + t) / (t + 1) ^ 2) := fun {t} ht1 => by
            ext
            · rw [moebiusAct_fst, subgroupN'_entry_00, subgroupN'_entry_01, subgroupN'_entry_10,
                subgroupN'_entry_11]; simp only [w]; field_simp [ht1]; ring
            · rw [moebiusAct_snd, subgroupN'_entry_10, subgroupN'_entry_11]
              simp only [w]; field_simp [ht1]; ring
          have hrad_y : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
              0 ≤ focalRad 0 (-1) (0, 1) (0 + t * w.1, 1 + t * w.2) :=
            Filter.Eventually.of_forall fun t => by
              rw [focalRad_def]; simp only [w]; linarith
          have hrad_gy : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
              0 ≤ focalRad 0 (-1) (moebiusAct 0 g (0, 1))
                (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) := by
            filter_upwards [(eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono
              nhdsWithin_le_nhds] with t ht1
            have ht1_ne : t + 1 ≠ 0 := by linarith
            rw [hgy, hgt_eq ht1_ne, focalRad_def]
            have h0 : (-1 : ℝ) * (t / (t + 1) - 0) ^ 2 + ((1 + t) / (t + 1) ^ 2 - 1) ^ 2 -
                0 * (-1) * ((1 + t) / (t + 1) ^ 2) ^ 2 = 0 := by
              field_simp [ht1_ne]; ring
            linarith
          have hden_div : Filter.Tendsto (fun t : ℝ =>
              lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (0 + t * w.1, 1 + t * w.2) / t)
              (nhdsWithin 0 {0}ᶜ) (nhds (-2)) := by
            have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
              continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim := ((hid.const_mul (-1 - σ_c)).sub (tendsto_const_nhds (x := (2 : ℝ))))
            rw [mul_zero, zero_sub] at hlim
            refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
            have hpf : focalParam 0 (-1) sign (0, 1) (0 + t * w.1, 1 + t * w.2) = t := by
              rw [focalParam_def, show (-1 : ℝ) * (0 + t * w.1 - 0) ^ 2 + (1 + t * w.2 - 1) ^ 2 -
                0 * (-1) * (1 + t * w.2) ^ 2 = 0 by simp only [w]; ring, Real.sqrt_zero]
              simp only [w]; ring
            rw [lengthFromFocusSq_of_ne_zero 0 (by norm_num), lengthFromFocusFormula_def, hpf]
            field_simp [Set.mem_compl_singleton_iff.mp ht]
          have hw : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
              lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (0 + t * w.1, 1 + t * w.2) ≠ 0 := by
            filter_upwards [hden_div.eventually_ne (by norm_num : (-2 : ℝ) ≠ 0)] with t ht h0
            rw [h0, zero_div] at ht; exact ht rfl
          have hnum_div : Filter.Tendsto (fun t : ℝ =>
              lengthFromFocusSq 0 (-1) σ_c sign (moebiusAct 0 g (0, 1))
                (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) / t)
              (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
            have hpf : Filter.Tendsto (fun t : ℝ =>
                focalParam 0 (-1) sign (0, 1) (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) / t)
                (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
              have hlim : Filter.Tendsto (fun t : ℝ => (-1 : ℝ) / (t + 1)) (nhdsWithin 0 {0}ᶜ)
                  (nhds (-1)) := by
                convert (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num) :
                  ContinuousAt (fun t : ℝ => (-1 : ℝ) / (t + 1)) 0).tendsto.mono_left
                  nhdsWithin_le_nhds using 2; norm_num
              refine hlim.congr' ?_
              filter_upwards [self_mem_nhdsWithin,
                (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono
                  nhdsWithin_le_nhds] with t ht ht1
              have ht1_ne : t + 1 ≠ 0 := by linarith
              rw [hgt_eq ht1_ne, focalParam_def,
                show (-1 : ℝ) * (t / (t + 1) - 0) ^ 2 + ((1 + t) / (t + 1) ^ 2 - 1) ^ 2 -
                  0 * (-1) * ((1 + t) / (t + 1) ^ 2) ^ 2 = 0 by field_simp [ht1_ne]; ring,
                Real.sqrt_zero]
              field_simp [Set.mem_compl_singleton_iff.mp ht, ht1_ne]; ring
            have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
              continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hcomb := (((hpf.mul hid).const_mul (-1 - σ_c)).sub
              (tendsto_const_nhds (x := (2 : ℝ)))).mul hpf
            rw [mul_zero, mul_zero, zero_sub, show -(2 : ℝ) * (-1) = 2 by norm_num] at hcomb
            refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
            rw [hgy, lengthFromFocusSq_of_ne_zero 0 (by norm_num), lengthFromFocusFormula_def]
            field_simp [Set.mem_compl_singleton_iff.mp ht]
          have hneg1 : Filter.Tendsto (fun t : ℝ =>
              lengthFromFocusSq 0 (-1) σ_c sign (moebiusAct 0 g (0, 1))
                (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) /
              lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (0 + t * w.1, 1 + t * w.2))
              (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
            have hdiv := hnum_div.div hden_div (by norm_num)
            rw [show (2 : ℝ) / (-2) = -1 by norm_num] at hdiv
            refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
            dsimp only [Pi.div_apply]
            rw [div_div_div_cancel_right₀ (Set.mem_compl_singleton_iff.mp ht)]
          linarith [tendsto_nhds_unique (hκ w hrad_y hrad_gy hw) hneg1]
      · rcases sq_eq_one_iff.mp hσr with rfl | rfl
        · exact absurd hconf (not_isSL2RealFocalConformal_of_mul_eq_one (by norm_num) hσr)
        · norm_num
    refine ⟨hσσr, ?_⟩; by_contra hbad; push Not at hbad
    have hconf_sq : IsSL2ConformalSq σ (lengthFromFocusSq σ σ_r σ_c sign) := by
      rw [isSL2ConformalSq_def]
      exact fun g y hy hD => (hcongr_mul hσσr hy hD).mpr (hconf g y hy hD)
    exact not_isSL2ConformalSq_lengthFromFocusSq_exceptional hσσr hσr hbad.1
      ((sq_eq_one_iff.mp hsign).resolve_left hbad.2) hconf_sq
  · rintro ⟨hσσr, hσc⟩ g y hy hD
    have hbase := isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_neg_one hσσr hσr hsign hσc
    rw [isSL2ConformalSq_def] at hbase
    exact (hcongr_mul hσσr hy hD).mp (hbase g y hy hD)

/-- Continuous branch of the complex square root of a real number `r : ℝ`:
`√r` for `0 ≤ r` and `I * √(-r)` for `r < 0`, satisfying `complexSqrt r ^ 2 = (r : ℂ)`. -/
noncomputable def complexSqrt (r : ℝ) : ℂ :=
  if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ)

theorem complexSqrt_def (r : ℝ) :
    complexSqrt r = if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ) := by
  rfl

@[simp] theorem complexSqrt_sq (r : ℝ) : complexSqrt r ^ 2 = (r : ℂ) := by
  unfold complexSqrt
  split_ifs with hr
  · norm_cast; exact Real.sq_sqrt hr
  · have hneg : 0 ≤ -r := by linarith
    calc (Complex.I * (Real.sqrt (-r) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (-r) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (-1) * ((-r : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hneg]
      _ = (r : ℂ) := by push_cast; ring

/-- Complex-valued focal parameter `p ∈ ℂ` extending `focalParam` via `complexSqrt`
(Proposition 5.1(3), `parabolic1.tex:3153–3155`). -/
noncomputable def focalParamC (σ σ_r sign : ℝ) (y y' : ℝ × ℝ) : ℂ :=
  (σ_r : ℂ) * (-((y'.2 - y.2 : ℝ) : ℂ) + (sign : ℂ) * complexSqrt (focalRad σ σ_r y y'))

theorem focalParamC_def (σ σ_r sign : ℝ) (y y' : ℝ × ℝ) :
    focalParamC σ σ_r sign y y' =
      (σ_r : ℂ) * (-((y'.2 - y.2 : ℝ) : ℂ) + (sign : ℂ) * complexSqrt (focalRad σ σ_r y y')) := by
  unfold focalParamC; rfl

/-- Complex-valued squared length from `σ_r`-focus `y` to `y'` (Proposition 5.1(3)). -/
noncomputable def lengthFromFocusSqC (σ σ_r σ_c sign : ℝ) (y y' : ℝ × ℝ) : ℂ :=
  let p := focalParamC σ σ_r sign y y'
  ((σ_r - σ_c : ℝ) : ℂ) * p ^ 2 - 2 * (y.2 : ℂ) * p

theorem lengthFromFocusSqC_def (σ σ_r σ_c sign : ℝ) (y y' : ℝ × ℝ) :
    lengthFromFocusSqC σ σ_r σ_c sign y y' =
      ((σ_r - σ_c : ℝ) : ℂ) * focalParamC σ σ_r sign y y' ^ 2 -
        2 * (y.2 : ℂ) * focalParamC σ σ_r sign y y' := by
  unfold lengthFromFocusSqC; rfl

/-- For `σ_r² = 1` and `sign² = 1`, `focalParamC` unconditionally satisfies the defining focal
quadratic of Lemma 5.3(2) over `ℂ` (including when `focalRad < 0` in the `σ * σ_r = 1` regime). -/
theorem focalParamC_satisfies_quadratic {σ σ_r sign : ℝ} (hσr : σ_r ^ 2 = 1)
    (hsign : sign ^ 2 = 1) (y y' : ℝ × ℝ) :
    let p := focalParamC σ σ_r sign y y'
    (σ_r : ℂ) * p ^ 2 + 2 * ((y'.2 - y.2 : ℝ) : ℂ) * p -
      (((y'.1 - y.1 : ℝ) : ℂ) ^ 2 - (σ : ℂ) * (y'.2 : ℂ) ^ 2) = 0 := by
  intro p
  have hσrC : (σ_r : ℂ) ^ 2 = 1 := by exact_mod_cast hσr
  have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
  set R : ℂ := complexSqrt (focalRad σ σ_r y y')
  have hR2 : R ^ 2 = (focalRad σ σ_r y y' : ℂ) := complexSqrt_sq _
  change (σ_r : ℂ) * ((σ_r : ℂ) * (-((y'.2 - y.2 : ℝ) : ℂ) + (sign : ℂ) * R)) ^ 2 +
      2 * ((y'.2 - y.2 : ℝ) : ℂ) *
        ((σ_r : ℂ) * (-((y'.2 - y.2 : ℝ) : ℂ) + (sign : ℂ) * R)) -
      (((y'.1 - y.1 : ℝ) : ℂ) ^ 2 - (σ : ℂ) * (y'.2 : ℂ) ^ 2) = 0
  rw [focalRad_def] at hR2
  push_cast at hR2 ⊢
  linear_combination (σ_r : ℂ) * (-((y'.2 : ℂ) - (y.2 : ℂ)) + (sign : ℂ) * R) ^ 2 * hσrC +
    (σ_r : ℂ) * R ^ 2 * hsignC + (σ_r : ℂ) * hR2 +
    (((y'.1 : ℂ) - (y.1 : ℂ)) ^ 2 - (σ : ℂ) * (y'.2 : ℂ) ^ 2) * hσrC

/-- Proposition 5.1(3) over `ℂ` in the `σ * σ_r = 1` regime (`(-1, -1)` and `(1, 1)`):
taking the continuous complex branch `focalParamC` gives a nonzero directional limit
`v² * ((σ_c - σ_r) - 2 i σ_r sign) ≠ 0` and genuine `SL(2, ℝ)`-conformality with positive real
conformal factor `1 / D(g, y)² > 0` for every `σ_c : ℝ` (`parabolic1.tex:3153–3155`). -/
theorem isSL2ComplexFocalConformal_of_mul_eq_one {σ σ_r σ_c sign : ℝ}
    (hσσr : σ * σ_r = 1) (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {y : ℝ × ℝ} (hy : 0 < y.2)
    (hD : 0 < cliffNormSq (moebiusDenom σ g y)) :
    let D := cliffNormSq (moebiusDenom σ g y)
    let L₀ : ℂ :=
      (y.2 : ℂ) ^ 2 * (((σ_c - σ_r : ℝ) : ℂ) - 2 * ((σ_r * sign : ℝ) : ℂ) * Complex.I)
    L₀ ≠ 0 ∧ 0 < 1 / D ^ 2 ∧
      ∀ w : ℝ × ℝ,
        Filter.Tendsto (fun t : ℝ =>
            lengthFromFocusSqC σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2))
          (nhdsWithin 0 {0}ᶜ) (nhds L₀) ∧
        (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          lengthFromFocusSqC σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) ∧
        Filter.Tendsto (fun t : ℝ =>
            lengthFromFocusSqC σ σ_r σ_c sign (moebiusAct σ g y)
              (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) /
            lengthFromFocusSqC σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2))
          (nhdsWithin 0 {0}ᶜ) (nhds ((1 / D ^ 2 : ℝ) : ℂ)) := by
  intro D L₀
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  have hsign_ne : sign ≠ 0 := fun h0 => by simp [h0] at hsign
  have hyC : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hfac_ne : (((σ_c - σ_r : ℝ) : ℂ) - 2 * ((σ_r * sign : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im] at him
    norm_num at him
    rcases him with rfl | rfl <;> contradiction
  have hL₀_ne : L₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hyC) hfac_ne
  have hlim_curve : ∀ (p : ℝ × ℝ) (hp : 0 < p.2) (q : ℝ → ℝ × ℝ),
      Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1) →
      Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2) →
      Filter.Tendsto (fun t => lengthFromFocusSqC σ σ_r σ_c sign p (q t))
        (nhdsWithin 0 {0}ᶜ)
        (nhds ((p.2 : ℂ) ^ 2 * (((σ_c - σ_r : ℝ) : ℂ) -
          2 * ((σ_r * sign : ℝ) : ℂ) * Complex.I))) := by
    intro p hp q hq1 hq2
    have hrad := tendsto_focalRad_of_mul_eq hσσr p q hq1 hq2
    rw [neg_one_mul] at hrad
    have hrad_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, focalRad σ σ_r p (q t) < 0 :=
      hrad.eventually (gt_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hp)))
    have hneg_rad : Filter.Tendsto (fun t => -focalRad σ σ_r p (q t))
        (nhdsWithin 0 {0}ᶜ) (nhds (p.2 ^ 2)) := by
      simpa using hrad.neg
    have hrt : Filter.Tendsto (fun t => Real.sqrt (-focalRad σ σ_r p (q t)))
        (nhdsWithin 0 {0}ᶜ) (nhds p.2) := by
      simpa [Real.sqrt_sq hp.le] using hneg_rad.sqrt
    have hcsqrt : Filter.Tendsto (fun t => complexSqrt (focalRad σ σ_r p (q t)))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I * (p.2 : ℂ))) := by
      have hmul := (tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hrt)
      refine hmul.congr' ?_
      filter_upwards [hrad_neg] with t ht
      change Complex.I * (Real.sqrt (-focalRad σ σ_r p (q t)) : ℂ) =
        complexSqrt (focalRad σ σ_r p (q t))
      rw [complexSqrt_def]
      split_ifs with hle
      · exact absurd ht (not_lt.mpr hle)
      · rfl
    have hq2C : Filter.Tendsto (fun t => ((q t).2 - p.2 : ℂ))
        (nhdsWithin 0 {0}ᶜ) (nhds (0 : ℂ)) := by
      have h0 : Filter.Tendsto (fun t => (q t).2 - p.2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using hq2.sub (tendsto_const_nhds (x := p.2))
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      simpa [Function.comp_def] using h1
    have hpf : Filter.Tendsto (fun t => focalParamC σ σ_r sign p (q t))
        (nhdsWithin 0 {0}ᶜ) (nhds (((σ_r * sign : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I)) := by
      have hcomb := (tendsto_const_nhds (x := (σ_r : ℂ))).mul
        (hq2C.neg.add ((tendsto_const_nhds (x := (sign : ℂ))).mul hcsqrt))
      convert hcomb using 2
      · simp [focalParamC]
      · push_cast; ring
    have hlen := ((tendsto_const_nhds (x := ((σ_r - σ_c : ℝ) : ℂ))).mul (hpf.pow 2)).sub
      ((tendsto_const_nhds (x := 2 * (p.2 : ℂ))).mul hpf)
    convert hlen using 2
    · rw [lengthFromFocusSqC_def]
    · have hσrC : (σ_r : ℂ) ^ 2 = 1 := by exact_mod_cast hσr
      have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
      rw [mul_pow, mul_pow, Complex.I_sq]
      push_cast
      linear_combination ((σ_r : ℂ) - (σ_c : ℂ)) * (p.2 : ℂ) ^ 2 * (sign : ℂ) ^ 2 * hσrC +
        ((σ_r : ℂ) - (σ_c : ℂ)) * (p.2 : ℂ) ^ 2 * hsignC
  refine ⟨hL₀_ne, div_pos one_pos (sq_pos_of_ne_zero hD.ne'), fun w => ?_⟩
  have hq1 : Filter.Tendsto (fun t : ℝ => y.1 + t * w.1) (nhdsWithin 0 {0}ᶜ) (nhds y.1) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => y.1 + t * w.1).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hq2 : Filter.Tendsto (fun t : ℝ => y.2 + t * w.2) (nhdsWithin 0 {0}ᶜ) (nhds y.2) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => y.2 + t * w.2).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim := hlim_curve y hy (fun t => (y.1 + t * w.1, y.2 + t * w.2)) hq1 hq2
  have hgy2_eq : (moebiusAct σ g y).2 = y.2 / D := by
    rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]
  have hgy2_pos : 0 < (moebiusAct σ g y).2 := hgy2_eq ▸ div_pos hy hD
  obtain ⟨hgu, hgv, _, _⟩ := tendsto_moebiusAct_line_and_slopes σ g y w hD.ne'
  have hnum_lim := hlim_curve (moebiusAct σ g y) hgy2_pos
    (fun t => moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) hgu hgv
  refine ⟨hden_lim, hden_lim.eventually_ne hL₀_ne, ?_⟩
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  convert hnum_lim.div hden_lim hL₀_ne using 2
  rw [hgy2_eq]; push_cast
  field_simp [hDC, hyC]
  exact (div_self (by convert hfac_ne using 1; push_cast; ring)).symm

/-- Parabolic unit cycles (Remark 5.5, `parabolic1.tex:3217`):
1. The symmetric `parabolicDistSq (0, 0) (u, v) = 1` defines two vertical lines `u = 1 ∨ u = -1`.
2. In contrast, the unit cycles `dSq (0, 1) (u, v) = 1` for `lengthFromCenterSq 0 1 σ_c` and
   `lengthFromFocusSq 0 0 σ_c 1` are parabolas. -/
theorem remark5_5_parabolic_unit_cycles (σ_c u v : ℝ) :
    (parabolicDistSq (0, 0) (u, v) = 1 ↔ u = 1 ∨ u = -1) ∧
      (lengthFromCenterSq 0 1 σ_c (0, 1) (u, v) = 1 ↔ u ^ 2 + 2 * v - σ_c = 1) ∧
      (v ≠ 1 → (lengthFromFocusSq 0 0 σ_c 1 (0, 1) (u, v) = 1 ↔
        -σ_c * (u ^ 2 / (2 * (v - 1))) ^ 2 - 2 * (u ^ 2 / (2 * (v - 1))) = 1)) := by
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rw [parabolicDistSq_def]; simp only [zero_sub, neg_sq]; exact sq_eq_one_iff
  · rw [lengthFromCenterSq_def]
    simp only [zero_sub, neg_sq, zero_mul, sub_zero, mul_one, one_pow]
  · rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def, focalParamParabolic_def]
    simp only [zero_sub, zero_mul, sub_zero, mul_one]

/-- Counterexample to full `σ_r ≠ 0` conformality of `lengthFromFocusSq` (Proposition 5.1(3),
`parabolic1.tex:3146`): at `σ = 0, σ_r = 1, σ_c = -1, sign = 1`, `g = subgroupN' (-1)` fixes
`y = (0, 1)` while along `w = (1, 0)` the right/left ratios converge to `2 + √5` and `√5 - 2`,
refuting `IsSL2ConformalSq 0 (lengthFromFocusSq 0 1 (-1) 1)`. -/
theorem errata_prop5_13_3_counterexample :
    let g := subgroupN' (-1 : ℝ); let y : ℝ × ℝ := (0, 1); let w : ℝ × ℝ := (1, 0)
    0 < y.2 ∧ 0 < cliffNormSq (moebiusDenom 0 g y) ∧
      (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) ∧
      Filter.Tendsto (fun t : ℝ =>
        lengthFromFocusSq 0 1 (-1) 1 (moebiusAct 0 g y)
          (moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2)) /
        lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 + Real.sqrt 5)) ∧
      Filter.Tendsto (fun t : ℝ =>
        lengthFromFocusSq 0 1 (-1) 1 (moebiusAct 0 g y)
          (moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2)) /
        lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (Real.sqrt 5 - 2)) ∧
      ¬ IsSL2ConformalSq 0 (lengthFromFocusSq 0 1 (-1) 1) := by
  intro g y w
  have hD : 0 < cliffNormSq (moebiusDenom 0 g y) := by
    rw [cliffNormSq_moebiusDenom, subgroupN'_entry_10, subgroupN'_entry_11]; norm_num [y]
  have hgy : moebiusAct 0 g y = (0, 1) := by
    ext
    · rw [moebiusAct_fst, subgroupN'_entry_00, subgroupN'_entry_01, subgroupN'_entry_10,
        subgroupN'_entry_11]; norm_num [y]
    · rw [moebiusAct_snd, subgroupN'_entry_10, subgroupN'_entry_11]; norm_num [y]
  have hden_eq : ∀ t : ℝ, lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2) =
      2 * |t| * (|t| - 1) := fun t => by
    rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero, lengthFromFocusFormula_def, focalParam_def]
    simp only [y, w, mul_one, mul_zero, add_zero, zero_add, sub_zero, sub_self, one_pow]
    rw [show (1 : ℝ) * t ^ 2 + 0 ^ 2 = t ^ 2 by ring, Real.sqrt_sq_eq_abs]; ring
  have hw_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0 := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht0 ht1
    rw [hden_eq]; have habs_pos : 0 < |t| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht0)
    have habs_lt : |t| < 1 := abs_lt.mpr ht1
    exact mul_ne_zero (mul_ne_zero two_ne_zero habs_pos.ne') (by linarith)
  have hpf_act : ∀ t : ℝ, -1 < t →
      focalParam 0 1 1 (0, 1) (moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2)) =
        ((2 * t + t ^ 2) + |t| * Real.sqrt (2 * t ^ 2 + 6 * t + 5)) / (t + 1) ^ 2 := by
    intro t ht; have ht1 : (0 : ℝ) < t + 1 := by linarith
    have hgt : moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2) =
        (t / (t + 1), 1 / (t + 1) ^ 2) := by
      ext
      · rw [moebiusAct_fst, subgroupN'_entry_00, subgroupN'_entry_01, subgroupN'_entry_10,
          subgroupN'_entry_11]; simp only [y, w]; field_simp [ht1.ne']; ring
      · rw [moebiusAct_snd, subgroupN'_entry_10, subgroupN'_entry_11]; simp only [y, w]
        field_simp [ht1.ne']; ring
    rw [hgt, focalParam_def, show (1 : ℝ) * (t / (t + 1) - 0) ^ 2 + (1 / (t + 1) ^ 2 - 1) ^ 2 -
        0 * 1 * (1 / (t + 1) ^ 2) ^ 2 = (t / (t + 1) ^ 2) ^ 2 * (2 * t ^ 2 + 6 * t + 5) by
      field_simp [ht1.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht1)]
    field_simp [ht1.ne']; ring
  set qPos : ℝ → ℝ := fun t => (2 + t + Real.sqrt (2 * t ^ 2 + 6 * t + 5)) / (t + 1) ^ 2
  set rPos : ℝ → ℝ := fun t => (2 * t * qPos t ^ 2 - 2 * qPos t) / (2 * t - 2)
  have hrPos : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 1 (-1) 1 (moebiusAct 0 g y)
        (moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2)) /
      lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 + Real.sqrt 5)) := by
    have hcont : ContinuousAt rPos 0 := by
      simp only [rPos, qPos]; refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
      refine ContinuousAt.sub (ContinuousAt.mul (by fun_prop) (ContinuousAt.pow ?_ 2))
        (ContinuousAt.mul continuousAt_const ?_) <;>
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hlim : Filter.Tendsto rPos (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 + Real.sqrt 5)) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; simp only [rPos, qPos]; norm_num
    have hIoi : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
    refine hlim.congr' ?_; filter_upwards [hIoi] with t ⟨ht0, ht1⟩
    rw [hgy, hden_eq, lengthFromFocusSq_of_ne_zero 0 one_ne_zero, lengthFromFocusFormula_def,
      hpf_act t (by linarith), abs_of_pos ht0]; simp only [rPos, qPos]
    field_simp [ht0.ne', pow_ne_zero 2 (by linarith : t + 1 ≠ 0), (by linarith : 2 * t - 2 ≠ 0)]
    ring
  set qNeg : ℝ → ℝ := fun t => (-2 - t + Real.sqrt (2 * t ^ 2 + 6 * t + 5)) / (t + 1) ^ 2
  set rNeg : ℝ → ℝ := fun t => (2 * (-t) * qNeg t ^ 2 - 2 * qNeg t) / (-2 * t - 2)
  have hrNeg : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 1 (-1) 1 (moebiusAct 0 g y)
        (moebiusAct 0 g (y.1 + t * w.1, y.2 + t * w.2)) /
      lengthFromFocusSq 0 1 (-1) 1 y (y.1 + t * w.1, y.2 + t * w.2))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (Real.sqrt 5 - 2)) := by
    have hcont : ContinuousAt rNeg 0 := by
      simp only [rNeg, qNeg]; refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
      refine ContinuousAt.sub (ContinuousAt.mul (by fun_prop) (ContinuousAt.pow ?_ 2))
        (ContinuousAt.mul continuousAt_const ?_) <;>
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hlim : Filter.Tendsto rNeg (nhdsWithin 0 (Set.Iio 0)) (nhds (Real.sqrt 5 - 2)) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      simp only [rNeg, qNeg]; norm_num; ring
    have hIio : Set.Ioo (-1 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (-1), isOpen_Ioi, by norm_num, fun x hx => ⟨hx.1, hx.2⟩⟩
    refine hlim.congr' ?_; filter_upwards [hIio] with t ⟨htm1, ht0⟩
    rw [hgy, hden_eq, lengthFromFocusSq_of_ne_zero 0 one_ne_zero, lengthFromFocusFormula_def,
      hpf_act t htm1, abs_of_neg ht0]; simp only [rNeg, qNeg]
    field_simp [ht0.ne, neg_ne_zero.mpr ht0.ne, pow_ne_zero 2 (by linarith : t + 1 ≠ 0),
      (by linarith : -2 * t - 2 ≠ 0)]; ring
  refine ⟨by norm_num [y], hD, hw_ne, hrPos, hrNeg, fun hconf => ?_⟩
  obtain ⟨_, κ, _, hκ⟩ := (isConformalSqAt_def 0 _ g y).mp
    ((isSL2ConformalSq_def 0 _).mp hconf g y (by norm_num [y]) hD)
  have hlim_all := hκ w hw_ne
  have hsub_pos : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 fun x (hx : 0 < x) => Set.mem_compl_singleton_iff.mpr hx.ne'
  have hsub_neg : nhdsWithin (0 : ℝ) (Set.Iio 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 fun x (hx : x < 0) => Set.mem_compl_singleton_iff.mpr hx.ne
  have _ : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have _ : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot := nhdsWithin_Iio_neBot le_rfl
  linarith [tendsto_nhds_unique (hlim_all.mono_left hsub_pos) hrPos,
    tendsto_nhds_unique (hlim_all.mono_left hsub_neg) hrNeg]

/-- Vertical parabolic conformality of `lengthFromFocusSq 0 0 σ_c sign` (Proposition 5.2,
Eq. (5.10), `parabolic1.tex:3191`): for fixed `y = (u, v)` (`v ≠ 0`, `c u + d ≠ 0`) and fixed
`u' ≠ u` (`c u' + d ≠ 0`), as `v' → +∞` along the vertical line `(u', v')`, the squared
focal-length ratio tends to `1 / (c u + d) ^ 4` and the unsquared ratio tends to
`1 / (c u + d) ^ 2`. -/
theorem parabolicFocalConformality_vertical (σ_c sign : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {u v u' : ℝ}
    (hv : v ≠ 0) (hu' : u' ≠ u) (hP : g.1 1 0 * u + g.1 1 1 ≠ 0)
    (hP' : g.1 1 0 * u' + g.1 1 1 ≠ 0) :
    let y : ℝ × ℝ := (u, v)
    Filter.Tendsto (fun v' : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y) (moebiusAct 0 g (u', v')) /
        lengthFromFocusSq 0 0 σ_c sign y (u', v'))
      Filter.atTop (nhds (1 / (g.1 1 0 * u + g.1 1 1) ^ 4)) ∧
    Filter.Tendsto (fun v' : ℝ =>
      Real.sqrt |lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y) (moebiusAct 0 g (u', v'))| /
        Real.sqrt |lengthFromFocusSq 0 0 σ_c sign y (u', v')|)
      Filter.atTop (nhds (1 / (g.1 1 0 * u + g.1 1 1) ^ 2)) := by
  intro y
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]; exact g.prop
  set P := g.1 1 0 * u + g.1 1 1; set P' := g.1 1 0 * u' + g.1 1 1
  have hinv0 : Filter.Tendsto (fun v' : ℝ => v'⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hact_u : ∀ x z : ℝ, g.1 1 0 * x + g.1 1 1 ≠ 0 →
      (moebiusAct 0 g (x, z)).1 = (g.1 0 0 * x + g.1 0 1) / (g.1 1 0 * x + g.1 1 1) :=
    fun x z hx => by rw [moebiusAct_fst]; simp only [zero_mul, sub_zero]; field_simp [hx]
  have hdu_g : ∀ v' : ℝ, (moebiusAct 0 g (u', v')).1 - (moebiusAct 0 g y).1 =
      (u' - u) / (P * P') := fun v' => by
    rw [hact_u u' v' hP', hact_u u v hP]
    change (g.1 0 0 * u' + g.1 0 1) / P' - (g.1 0 0 * u + g.1 0 1) / P = (u' - u) / (P * P')
    field_simp [hP, hP']; dsimp only [P, P']; linear_combination (u' - u) * hdet
  have hvp : Filter.Tendsto (fun v' : ℝ => v' * focalParamParabolic 0 y (u', v'))
      Filter.atTop (nhds ((u' - u) ^ 2 / 2)) := by
    have hd : Filter.Tendsto (fun v' : ℝ => 2 * (1 - v * v'⁻¹)) Filter.atTop (nhds 2) := by
      convert ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv0.const_mul v)).const_mul 2 using 2
      ring
    refine ((tendsto_const_nhds (x := (u' - u) ^ 2)).div hd two_ne_zero).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 |v|)] with v' hv'
    have hv'_pos : 0 < v' := lt_of_le_of_lt (le_max_left _ _) hv'
    have hv'_sub : v' - v ≠ 0 := by
      linarith [(abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hv')).2]
    rw [focalParamParabolic_def]; simp only [Pi.div_apply, y]
    field_simp [hv'_pos.ne', hv'_sub]; ring
  have hp0 : Filter.Tendsto (fun v' : ℝ => focalParamParabolic 0 y (u', v'))
      Filter.atTop (nhds 0) := by
    have hm := hvp.mul hinv0; rw [mul_zero] at hm; refine hm.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v' hv'; field_simp [hv'.ne']
  have hvpf : Filter.Tendsto (fun v' : ℝ =>
      v' * focalParamParabolic 0 (moebiusAct 0 g y) (moebiusAct 0 g (u', v')))
      Filter.atTop (nhds ((u' - u) ^ 2 / (2 * P ^ 2))) := by
    have hd : Filter.Tendsto (fun v' : ℝ => 2 * (1 / P' ^ 2 - (v / P ^ 2) * v'⁻¹))
        Filter.atTop (nhds (2 / P' ^ 2)) := by
      convert ((tendsto_const_nhds (x := 1 / P' ^ 2)).sub
        (hinv0.const_mul (v / P ^ 2))).const_mul 2 using 2; ring
    have hq := (tendsto_const_nhds (x := ((u' - u) / (P * P')) ^ 2)).div hd
      (div_ne_zero two_ne_zero (pow_ne_zero 2 hP'))
    rw [show ((u' - u) / (P * P')) ^ 2 / (2 / P' ^ 2) = (u' - u) ^ 2 / (2 * P ^ 2) by
      field_simp [hP, hP']] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 (|v| * P' ^ 2 / P ^ 2))] with v' hv'
    have hv'_pos : 0 < v' := lt_of_le_of_lt (le_max_left _ _) hv'
    have hv'_gt : |v| * P' ^ 2 / P ^ 2 < v' := lt_of_le_of_lt (le_max_right _ _) hv'
    have hsnd_y : (moebiusAct 0 g y).2 = v / P ^ 2 := by rw [moebiusAct_snd]; simp [y, P]
    have hsnd_y' : (moebiusAct 0 g (u', v')).2 = v' / P' ^ 2 := by rw [moebiusAct_snd]; simp [P']
    rw [focalParamParabolic_def, hdu_g v', hsnd_y, hsnd_y']
    have hsub_ne : v' / P' ^ 2 - v / P ^ 2 ≠ 0 := fun h0 => by
      have heq : v' = v * P' ^ 2 / P ^ 2 := by field_simp [hP, hP'] at h0 ⊢; linarith
      have hle : v * P' ^ 2 / P ^ 2 ≤ |v| * P' ^ 2 / P ^ 2 := by gcongr; exact le_abs_self v
      linarith
    simp only [Pi.div_apply, zero_mul, sub_zero]; field_simp [hv'_pos.ne', hP, hP', hsub_ne]
  have hpf0 : Filter.Tendsto (fun v' : ℝ =>
      focalParamParabolic 0 (moebiusAct 0 g y) (moebiusAct 0 g (u', v')))
      Filter.atTop (nhds 0) := by
    have hm := hvpf.mul hinv0; rw [mul_zero] at hm; refine hm.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v' hv'; field_simp [hv'.ne']
  have hden_lim : Filter.Tendsto (fun v' : ℝ => v' * lengthFromFocusSq 0 0 σ_c sign y (u', v'))
      Filter.atTop (nhds (-v * (u' - u) ^ 2)) := by
    have hc := (((hp0.const_mul (-σ_c)).mul hvp).sub (hvp.const_mul (2 * v)))
    rw [show -σ_c * 0 * ((u' - u) ^ 2 / 2) - 2 * v * ((u' - u) ^ 2 / 2) =
        -v * (u' - u) ^ 2 by ring] at hc
    exact hc.congr fun v' => by rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def]; ring
  have hnum_lim : Filter.Tendsto (fun v' : ℝ =>
      v' * lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y) (moebiusAct 0 g (u', v')))
      Filter.atTop (nhds (-v * (u' - u) ^ 2 / P ^ 4)) := by
    have hgy2 : (moebiusAct 0 g y).2 = v / P ^ 2 := by rw [moebiusAct_snd]; simp [y, P]
    have hc := (((hpf0.const_mul (-σ_c)).mul hvpf).sub (hvpf.const_mul (2 * (v / P ^ 2))))
    rw [show -σ_c * 0 * ((u' - u) ^ 2 / (2 * P ^ 2)) -
        2 * (v / P ^ 2) * ((u' - u) ^ 2 / (2 * P ^ 2)) =
        -v * (u' - u) ^ 2 / P ^ 4 by field_simp [hP]; ring] at hc
    exact hc.congr fun v' => by
      rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def, hgy2]; ring
  have hden_val_ne : -v * (u' - u) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hv) (pow_ne_zero 2 (sub_ne_zero.mpr hu'))
  have hsq_lim : Filter.Tendsto (fun v' : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y) (moebiusAct 0 g (u', v')) /
        lengthFromFocusSq 0 0 σ_c sign y (u', v')) Filter.atTop (nhds (1 / P ^ 4)) := by
    have hq := hnum_lim.div hden_lim hden_val_ne
    rw [show (-v * (u' - u) ^ 2 / P ^ 4) / (-v * (u' - u) ^ 2) = 1 / P ^ 4 by
      field_simp [hden_val_ne, hP]] at hq
    refine hq.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v' hv'
    simp only [Pi.div_apply]; exact mul_div_mul_left _ _ hv'.ne'
  have hden_ev_ne : ∀ᶠ v' : ℝ in Filter.atTop, lengthFromFocusSq 0 0 σ_c sign y (u', v') ≠ 0 := by
    filter_upwards [hden_lim.eventually_ne hden_val_ne] with v' hv' h0
    rw [h0, mul_zero] at hv'; exact hv' rfl
  refine ⟨hsq_lim, ?_⟩; have hrt := sqrt_abs_ratio_tendsto hsq_lim (by positivity) hden_ev_ne
  rwa [show Real.sqrt (1 / P ^ 4) = 1 / P ^ 2 by
    rw [show (1 : ℝ) / P ^ 4 = (1 / P ^ 2) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]] at hrt

/-- Directional focal-length factor in the parabolic point space (`σ = 0, σ_r = 0`,
Eq. (6.5), `parabolic1.tex:3633`): along `t ↦ y₀ + t • w`, the squared ratio
tends to `1 / (P ^ 2 * (P ^ 2 - 2 K c v₀ P))` and the unsquared ratio tends to
`1 / (|P| * √|P ^ 2 - 2 K c v₀ P|)`. -/
theorem directionalFocalLengthFactor_parabolic (σ_c sign : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {u₀ v₀ u v : ℝ}
    (hv₀ : v₀ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hP : g.1 1 0 * u₀ + g.1 1 1 ≠ 0)
    (hM : (g.1 1 0 * u₀ + g.1 1 1) - 2 * (u / v) * g.1 1 0 * v₀ ≠ 0) :
    let y₀ : ℝ × ℝ := (u₀, v₀); let w : ℝ × ℝ := (u, v)
    let P := g.1 1 0 * u₀ + g.1 1 1; let K := u / v
    Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)) /
        lengthFromFocusSq 0 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (P ^ 2 * (P ^ 2 - 2 * K * g.1 1 0 * v₀ * P)))) ∧
    Filter.Tendsto (fun t : ℝ =>
      Real.sqrt |lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2))| /
        Real.sqrt |lengthFromFocusSq 0 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2)|)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (|P| * Real.sqrt |P ^ 2 - 2 * K * g.1 1 0 * v₀ * P|))) := by
  intro y₀ w P K
  have hD : cliffNormSq (moebiusDenom 0 g y₀) ≠ 0 := by
    rw [cliffNormSq_moebiusDenom]; simpa [y₀, P] using pow_ne_zero 2 hP
  obtain ⟨_, _, hs1, hs2⟩ := tendsto_moebiusAct_line_and_slopes 0 g y₀ w hD
  have hdu' : (moebiusDerivVec 0 g y₀ w).1 = u / P ^ 2 := by
    rw [moebiusDerivVec_fst]; simp only [y₀, w, P, zero_mul, add_zero, sub_zero]
    field_simp [hP]; ring
  have hdv' : (moebiusDerivVec 0 g y₀ w).2 = v * (P - 2 * K * g.1 1 0 * v₀) / P ^ 3 := by
    rw [moebiusDerivVec_snd]; simp only [y₀, w, P, K, zero_mul, add_zero, sub_zero]
    field_simp [hP, hv]; ring
  have hdv'_ne : (moebiusDerivVec 0 g y₀ w).2 ≠ 0 := by
    rw [hdv']; exact div_ne_zero (mul_ne_zero hv hM) (pow_ne_zero 3 hP)
  rw [hdu'] at hs1
  have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_sl : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (-v₀ * u ^ 2 / v)) := by
    have hc : Filter.Tendsto (fun t : ℝ => -σ_c * t * (u ^ 2 / (2 * v)) ^ 2 -
        2 * v₀ * (u ^ 2 / (2 * v))) (nhdsWithin 0 {0}ᶜ) (nhds (-v₀ * u ^ 2 / v)) := by
      convert ((hid.const_mul (-σ_c)).mul_const ((u ^ 2 / (2 * v)) ^ 2)).sub
        (tendsto_const_nhds (x := 2 * v₀ * (u ^ 2 / (2 * v)))) using 2; field_simp [hv]; ring
    refine hc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def, focalParamParabolic_def]
    simp only [y₀, w]; field_simp [Set.mem_compl_singleton_iff.mp ht, hv]; ring
  have hpf_sl : Filter.Tendsto (fun t : ℝ =>
      focalParamParabolic 0 (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (u ^ 2 / (2 * v * P * (P - 2 * K * g.1 1 0 * v₀)))) := by
    have hq := (hs1.pow 2).div (hs2.const_mul 2) (mul_ne_zero two_ne_zero hdv'_ne)
    rw [hdv', show (u / P ^ 2) ^ 2 / (2 * (v * (P - 2 * K * g.1 1 0 * v₀) / P ^ 3)) =
        u ^ 2 / (2 * v * P * (P - 2 * K * g.1 1 0 * v₀)) by field_simp [hP, hv, hM]] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs2.eventually_ne hdv'_ne] with t ht hst
    have hsub_ne : (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)).2 -
        (moebiusAct 0 g y₀).2 ≠ 0 := fun h0 => by simp [h0] at hst
    rw [focalParamParabolic_def]; simp only [Pi.div_apply, zero_mul, sub_zero]
    field_simp [Set.mem_compl_singleton_iff.mp ht, hsub_ne]
  have hpf0 : Filter.Tendsto (fun t : ℝ =>
      focalParamParabolic 0 (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2))) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hm := hpf_sl.mul hid; rw [mul_zero] at hm; refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (Set.mem_compl_singleton_iff.mp ht)
  have hnum_sl : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)) / t) (nhdsWithin 0 {0}ᶜ)
      (nhds ((-v₀ * u ^ 2 / v) / (P ^ 2 * (P ^ 2 - 2 * K * g.1 1 0 * v₀ * P)))) := by
    have hgy2 : (moebiusAct 0 g y₀).2 = v₀ / P ^ 2 := by rw [moebiusAct_snd]; simp [y₀, P]
    have hc := ((hpf0.const_mul (-σ_c)).mul hpf_sl).sub (hpf_sl.const_mul (2 * (v₀ / P ^ 2)))
    rw [show -σ_c * 0 * (u ^ 2 / (2 * v * P * (P - 2 * K * g.1 1 0 * v₀))) -
        2 * (v₀ / P ^ 2) * (u ^ 2 / (2 * v * P * (P - 2 * K * g.1 1 0 * v₀))) =
        (-v₀ * u ^ 2 / v) / (P ^ 2 * (P ^ 2 - 2 * K * g.1 1 0 * v₀ * P)) by
      rw [show P ^ 2 - 2 * K * g.1 1 0 * v₀ * P = P * (P - 2 * K * g.1 1 0 * v₀) by ring]
      field_simp [hv, hP, hM]; ring] at hc
    refine hc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def, hgy2]
    field_simp [Set.mem_compl_singleton_iff.mp ht]; ring
  have hden_val_ne : -v₀ * u ^ 2 / v ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv₀) (pow_ne_zero 2 hu)) hv
  have hsq_lim : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq 0 0 σ_c sign (moebiusAct 0 g y₀)
        (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)) /
        lengthFromFocusSq 0 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (P ^ 2 * (P ^ 2 - 2 * K * g.1 1 0 * v₀ * P)))) := by
    have hq := hnum_sl.div hden_sl hden_val_ne
    rw [div_div_cancel_left₀ hden_val_ne, ← one_div] at hq
    refine hq.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Pi.div_apply]; field_simp [Set.mem_compl_singleton_iff.mp ht]
  refine ⟨hsq_lim, ?_⟩
  have hden_ev_ne : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      lengthFromFocusSq 0 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2) ≠ 0 := by
    filter_upwards [hden_sl.eventually_ne hden_val_ne] with t ht h0
    rw [h0, zero_div] at ht; exact ht rfl
  have habs := hsq_lim.abs.sqrt
  rw [show Real.sqrt |1 / (P ^ 2 * (P ^ 2 - 2 * K * g.1 1 0 * v₀ * P))| =
      1 / (|P| * Real.sqrt |P ^ 2 - 2 * K * g.1 1 0 * v₀ * P|) by
    rw [abs_div, abs_one, abs_mul, abs_pow, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (sq_nonneg |P|), Real.sqrt_sq (abs_nonneg P)]] at habs
  refine habs.congr' ?_; filter_upwards [hden_ev_ne] with t _
  rw [abs_div, Real.sqrt_div (abs_nonneg _)]

/-- Directional focal-length factor in the non-parabolic point spaces (`σ ≠ 0, σ_r = 0, σ_c ≠ 0`,
Eq. (6.5), `parabolic1.tex:3633`): along `t ↦ y₀ + t • w`, the squared ratio
tends to `1 / (P ^ 2 + σ (c v₀) ^ 2 - 2 K c v₀ P) ^ 2` and the unsquared ratio tends to
`1 / |P ^ 2 + σ (c v₀) ^ 2 - 2 K c v₀ P|`. -/
theorem directionalFocalLengthFactor_nonparabolic {σ σ_c : ℝ} (hσ : σ ≠ 0) (hσc : σ_c ≠ 0)
    (sign : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {u₀ v₀ u v : ℝ}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) (hD : cliffNormSq (moebiusDenom σ g (u₀, v₀)) ≠ 0)
    (hdv' : (moebiusDerivVec σ g (u₀, v₀) (u, v)).2 ≠ 0) :
    let y₀ : ℝ × ℝ := (u₀, v₀); let w : ℝ × ℝ := (u, v)
    let P := g.1 1 0 * u₀ + g.1 1 1; let K := u / v
    let M := P ^ 2 + σ * (g.1 1 0 * v₀) ^ 2 - 2 * K * g.1 1 0 * v₀ * P
    Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq σ 0 σ_c sign (moebiusAct σ g y₀)
        (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)) /
        lengthFromFocusSq σ 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / M ^ 2)) ∧
    Filter.Tendsto (fun t : ℝ =>
      Real.sqrt |lengthFromFocusSq σ 0 σ_c sign (moebiusAct σ g y₀)
        (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2))| /
        Real.sqrt |lengthFromFocusSq σ 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2)|)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / |M|)) := by
  intro y₀ w P K M; set D := cliffNormSq (moebiusDenom σ g y₀)
  have hD_eq : D = P ^ 2 - σ * (g.1 1 0 * v₀) ^ 2 := by
    dsimp only [D, y₀, P]; rw [cliffNormSq_moebiusDenom]
  have hdv'_eq : (moebiusDerivVec σ g y₀ w).2 = v * M / D ^ 2 := by
    rw [moebiusDerivVec_snd]; simp only [y₀, w, P, K, M, hD_eq]; field_simp [hv, hD]; ring
  have hM_ne : M ≠ 0 := fun h0 => hdv' (by rw [hdv'_eq, h0, mul_zero, zero_div])
  obtain ⟨hgu, hgv, _, hs2⟩ := tendsto_moebiusAct_line_and_slopes σ g y₀ w hD
  have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htp_den : Filter.Tendsto (fun t : ℝ =>
      t * focalParamParabolic σ y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-σ * v₀ ^ 2 / (2 * v))) := by
    have hc : Filter.Tendsto (fun t : ℝ => ((t * u) ^ 2 - σ * (v₀ + t * v) ^ 2) / (2 * v))
        (nhdsWithin 0 {0}ᶜ) (nhds (-σ * v₀ ^ 2 / (2 * v))) := by
      convert ((by fun_prop : Continuous fun t : ℝ =>
        ((t * u) ^ 2 - σ * (v₀ + t * v) ^ 2) / (2 * v)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds using 2; ring
    refine hc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    rw [focalParamParabolic_def]; simp only [y₀, w]
    field_simp [Set.mem_compl_singleton_iff.mp ht, hv]; ring
  have ht2_den : Filter.Tendsto (fun t : ℝ =>
      t ^ 2 * lengthFromFocusSq σ 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2)) := by
    have hc := ((htp_den.pow 2).const_mul (-σ_c)).sub ((hid.mul htp_den).const_mul (2 * v₀))
    rw [show -σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2 - 2 * v₀ * (0 * (-σ * v₀ ^ 2 / (2 * v))) =
        -σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2 by ring] at hc
    exact hc.congr fun t => by rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def]; ring
  have hgy2 : (moebiusAct σ g y₀).2 = v₀ / D := by
    rw [moebiusAct_snd]; dsimp only [y₀, P] at hD_eq ⊢; rw [← hD_eq]
  have htp_num : Filter.Tendsto (fun t : ℝ =>
      t * focalParamParabolic σ (moebiusAct σ g y₀)
        (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)))
      (nhdsWithin 0 {0}ᶜ) (nhds (-σ * v₀ ^ 2 / (2 * v * M))) := by
    have hnum_c : Filter.Tendsto (fun t : ℝ =>
        ((moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)).1 - (moebiusAct σ g y₀).1) ^ 2 -
          σ * (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)).2 ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (-σ * (v₀ / D) ^ 2)) := by
      have h := ((hgu.sub (tendsto_const_nhds (x := (moebiusAct σ g y₀).1))).pow 2).sub
        ((hgv.pow 2).const_mul σ)
      rwa [hgy2, show ((moebiusAct σ g y₀).1 - (moebiusAct σ g y₀).1) ^ 2 - σ * (v₀ / D) ^ 2 =
          -σ * (v₀ / D) ^ 2 by ring] at h
    have hq := hnum_c.div (hs2.const_mul 2) (mul_ne_zero two_ne_zero hdv')
    rw [hdv'_eq, show (-σ * (v₀ / D) ^ 2) / (2 * (v * M / D ^ 2)) =
        -σ * v₀ ^ 2 / (2 * v * M) by field_simp [hD, hv, hM_ne]] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs2.eventually_ne hdv'] with t ht hst
    have hsub_ne : (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)).2 -
        (moebiusAct σ g y₀).2 ≠ 0 := fun h0 => by simp [h0] at hst
    rw [focalParamParabolic_def]; simp only [Pi.div_apply]
    field_simp [Set.mem_compl_singleton_iff.mp ht, hsub_ne]
  have ht2_num : Filter.Tendsto (fun t : ℝ =>
      t ^ 2 * lengthFromFocusSq σ 0 σ_c sign (moebiusAct σ g y₀)
        (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((-σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2) / M ^ 2)) := by
    have hc := ((htp_num.pow 2).const_mul (-σ_c)).sub
      ((hid.mul htp_num).const_mul (2 * (moebiusAct σ g y₀).2))
    rw [show -σ_c * (-σ * v₀ ^ 2 / (2 * v * M)) ^ 2 -
        2 * (moebiusAct σ g y₀).2 * (0 * (-σ * v₀ ^ 2 / (2 * v * M))) =
        (-σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2) / M ^ 2 by field_simp [hv, hM_ne]; ring] at hc
    exact hc.congr fun t => by rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def]; ring
  have hden_val_ne : -σ_c * (-σ * v₀ ^ 2 / (2 * v)) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hσc) (pow_ne_zero 2
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ) (pow_ne_zero 2 hv₀))
        (mul_ne_zero two_ne_zero hv)))
  have hsq_lim : Filter.Tendsto (fun t : ℝ =>
      lengthFromFocusSq σ 0 σ_c sign (moebiusAct σ g y₀)
        (moebiusAct σ g (y₀.1 + t * w.1, y₀.2 + t * w.2)) /
        lengthFromFocusSq σ 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / M ^ 2)) := by
    have hq := ht2_num.div ht2_den hden_val_ne
    rw [div_div_cancel_left₀ hden_val_ne, ← one_div] at hq
    refine hq.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht))
  have hden_ev_ne : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      lengthFromFocusSq σ 0 σ_c sign y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2) ≠ 0 := by
    filter_upwards [ht2_den.eventually_ne hden_val_ne] with t ht h0
    rw [h0, mul_zero] at ht; exact ht rfl
  refine ⟨hsq_lim, ?_⟩
  have hrt := sqrt_abs_ratio_tendsto hsq_lim (by positivity) hden_ev_ne
  rwa [show Real.sqrt (1 / M ^ 2) = 1 / |M| by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, one_div]] at hrt

/-- Counterexample showing the printed directional factor
`1 / ((d + c u₀)^2 + σ c^2 v₀^2 - 2 K c v₀ (d + c u₀))` disagrees with both the unsquared (`1/6`)
and squared (`1/36`) focal-length limits in the parabolic regime (`σ = 0, u₀ = 0, v₀ = 1,
u = 1, v = 1`), where the printed expression evaluates to `1/9`. -/
theorem errata_eq_focal_length_factor_counterexample :
    let g := subgroupA (Units.mk0 2 two_ne_zero) * subgroupN' (5 / 8 : ℝ)
    let y₀ : ℝ × ℝ := (0, 1); let w : ℝ × ℝ := (1, 1); let K : ℝ := w.1 / w.2
    let printed := 1 / ((g.1 1 1 + g.1 1 0 * y₀.1) ^ 2 + 0 * g.1 1 0 ^ 2 * y₀.2 ^ 2 -
      2 * K * g.1 1 0 * y₀.2 * (g.1 1 1 + g.1 1 0 * y₀.1))
    0 < y₀.2 ∧ 0 < cliffNormSq (moebiusDenom 0 g y₀) ∧ printed = 1 / 9 ∧
      Filter.Tendsto (fun t : ℝ =>
        lengthFromFocusSq 0 0 1 1 (moebiusAct 0 g y₀)
          (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2)) /
          lengthFromFocusSq 0 0 1 1 y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2))
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / 36)) ∧
      Filter.Tendsto (fun t : ℝ =>
        Real.sqrt |lengthFromFocusSq 0 0 1 1 (moebiusAct 0 g y₀)
          (moebiusAct 0 g (y₀.1 + t * w.1, y₀.2 + t * w.2))| /
          Real.sqrt |lengthFromFocusSq 0 0 1 1 y₀ (y₀.1 + t * w.1, y₀.2 + t * w.2)|)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / 6)) ∧
      (1 / 36 : ℝ) ≠ printed ∧ (1 / 6 : ℝ) ≠ printed := by
  intro g y₀ w K printed
  have hA10 : (subgroupA (Units.mk0 (2 : ℝ) two_ne_zero)).1 1 0 = 0 := rfl
  have hA11 : (subgroupA (Units.mk0 (2 : ℝ) two_ne_zero)).1 1 1 = 2 := rfl
  have hg10 : g.1 1 0 = -5 / 4 := by
    simp only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hA10, hA11, subgroupN'_entry_00, subgroupN'_entry_10]; norm_num
  have hg11 : g.1 1 1 = 2 := by
    simp only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hA10, hA11, subgroupN'_entry_01, subgroupN'_entry_11]; norm_num
  have hD : 0 < cliffNormSq (moebiusDenom 0 g y₀) := by
    rw [cliffNormSq_moebiusDenom, hg10, hg11]; norm_num [y₀]
  have hpr : printed = 1 / 9 := by simp only [printed, K, y₀, w, hg10, hg11]; norm_num
  obtain ⟨hsq, hrt⟩ := directionalFocalLengthFactor_parabolic (1 : ℝ) 1 g (u₀ := 0) (v₀ := 1)
    (u := 1) (v := 1) one_ne_zero one_ne_zero one_ne_zero
    (by rw [hg10, hg11]; norm_num) (by rw [hg10, hg11]; norm_num)
  refine ⟨by norm_num [y₀], hD, hpr,
    by convert hsq using 2; rw [hg10, hg11]; norm_num, ?_,
    by rw [hpr]; norm_num, by rw [hpr]; norm_num⟩
  convert hrt using 2; rw [hg10, hg11]; norm_num
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
end FocalConformalityAndFactors

/-! ### 2. Möbius-Invariant Curve Length and Zero-Radius Parabola Arcs (§5.2) -/

section InvariantArcLength

/-- Pointwise EPH line element `√|du² - σ dv²| / v` at `y = (u, v)` on tangent vector `w`. -/
noncomputable def ephLineElement (σ : ℝ) (y w : ℝ × ℝ) : ℝ :=
  Real.sqrt |w.1 ^ 2 - σ * w.2 ^ 2| / y.2
theorem ephLineElement_def (σ : ℝ) (y w : ℝ × ℝ) :
    ephLineElement σ y w = Real.sqrt |w.1 ^ 2 - σ * w.2 ^ 2| / y.2 := by rfl

/-- EPH curve length `∫_{a}^{b} (√|u'(t)² - σ v'(t)²| / v(t)) dt` along `γ : ℝ → ℝ × ℝ`
(Eq. (5.11), `parabolic1.tex:3243`). -/
noncomputable def arcLengthEPH (σ : ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ephLineElement σ (γ t) (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t)
theorem arcLengthEPH_def (σ : ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    arcLengthEPH σ γ a b = ∫ t in a..b,
      ephLineElement σ (γ t) (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t) := by rfl

/-- Step 1 of invariant curve length: at `e₁ = (0, 1)`, every element `fixSubgroupMat σ a b hab`
of the stabilizer of `e₁` fixes `(0, 1)` with unit denominator norm and preserves both the
quadratic line element `du² - σ dv²` and `ephLineElement`. -/
theorem moebiusDerivVec_quadForm_fixSubgroupMat (σ a b : ℝ) (hab : a ^ 2 - σ * b ^ 2 = 1)
    (w : ℝ × ℝ) :
    let g := fixSubgroupMat σ a b hab
    moebiusAct σ g (0, 1) = (0, 1) ∧ cliffNormSq (moebiusDenom σ g (0, 1)) = 1 ∧
      (moebiusDerivVec σ g (0, 1) w).1 ^ 2 - σ * (moebiusDerivVec σ g (0, 1) w).2 ^ 2 =
        w.1 ^ 2 - σ * w.2 ^ 2 ∧
      ephLineElement σ (moebiusAct σ g (0, 1)) (moebiusDerivVec σ g (0, 1) w) =
        ephLineElement σ (0, 1) w := by
  intro g
  obtain ⟨hfix, hden_ne⟩ := (moebiusAct_fixE1_iff σ g).mpr ⟨a, b, hab, rfl⟩
  have hden1 : cliffNormSq (moebiusDenom σ g (0, 1)) = 1 := by
    have hsnd := congrArg Prod.snd hfix; rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom] at hsnd
    simpa using ((div_eq_one_iff_eq hden_ne).mp hsnd).symm
  have hquad : (moebiusDerivVec σ g (0, 1) w).1 ^ 2 -
      σ * (moebiusDerivVec σ g (0, 1) w).2 ^ 2 = w.1 ^ 2 - σ * w.2 ^ 2 := by
    rw [moebiusDerivVec_quadForm σ g (0, 1) w hden_ne, hden1, one_pow, div_one]
  exact ⟨hfix, hden1, hquad, by rw [ephLineElement_def, ephLineElement_def, hfix, hquad]⟩

/-- Pointwise Möbius invariance of `ephLineElement` under positive denominator norm. -/
theorem ephLineElement_moebiusAct (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) (hden : 0 < cliffNormSq (moebiusDenom σ g y)) :
    ephLineElement σ (moebiusAct σ g y) (moebiusDerivVec σ g y w) = ephLineElement σ y w := by
  set D := cliffNormSq (moebiusDenom σ g y)
  rw [ephLineElement_def, ephLineElement_def, moebiusDerivVec_quadForm σ g y w hden.ne',
    moebiusAct_snd, ← cliffNormSq_moebiusDenom, abs_div, abs_pow, Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq (abs_nonneg D), abs_of_pos hden, div_div_div_cancel_right₀ hden.ne']

/-- Step 2 of invariant curve length: `ephLineElement` is preserved by `subgroupA α` and
`subgroupN ν` at every point `y` and tangent vector `w`. -/
theorem ephLineElement_ax_plus_b_invariance (σ : ℝ) (α : ℝˣ) (ν : ℝ) (y w : ℝ × ℝ) :
    ephLineElement σ (moebiusAct σ (subgroupA α) y) (moebiusDerivVec σ (subgroupA α) y w) =
        ephLineElement σ y w ∧
      ephLineElement σ (moebiusAct σ (subgroupN ν) y) (moebiusDerivVec σ (subgroupN ν) y w) =
        ephLineElement σ y w := by
  have hA10 : (subgroupA α).1 1 0 = 0 := rfl; have hA11 : (subgroupA α).1 1 1 = (α : ℝ) := rfl
  have hN10 : (subgroupN ν).1 1 0 = 0 := rfl; have hN11 : (subgroupN ν).1 1 1 = 1 := rfl
  refine ⟨ephLineElement_moebiusAct σ (subgroupA α) y w ?_,
    ephLineElement_moebiusAct σ (subgroupN ν) y w ?_⟩
  · rw [cliffNormSq_moebiusDenom, hA10, hA11]; simpa using sq_pos_of_ne_zero (Units.ne_zero α)
  · rw [cliffNormSq_moebiusDenom, hN10, hN11]; norm_num

/-- Möbius invariance of `arcLengthEPH` on the upper half-plane (Lemma 5.4,
Eq. (5.11), `parabolic1.tex:3238,3243`) for differentiable curves `γ` with
`0 < (γ t).2` and `0 < cliffNormSq (moebiusDenom σ g (γ t))`. -/
theorem arcLengthEPH_moebiusAct (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ1 : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (fun s => (γ s).1) t)
    (hγ2 : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ (fun s => (γ s).2) t)
    (hupper : ∀ t ∈ Set.uIcc a b, 0 < (γ t).2)
    (hden : ∀ t ∈ Set.uIcc a b, 0 < cliffNormSq (moebiusDenom σ g (γ t))) :
    (∀ t ∈ Set.uIcc a b, 0 < (moebiusAct σ g (γ t)).2) ∧
      arcLengthEPH σ (fun t => moebiusAct σ g (γ t)) a b = arcLengthEPH σ γ a b := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]; exact div_pos (hupper t ht) (hden t ht)
  · rw [arcLengthEPH_def, arcLengthEPH_def]; refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨hd1, hd2⟩ := hasDerivAt_moebiusAct_comp σ g
      (w := (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t))
      (hγ1 t ht).hasDerivAt (hγ2 t ht).hasDerivAt (hden t ht).ne'
    rw [hd1.deriv, hd2.deriv, ephLineElement_moebiusAct σ g (γ t) _ (hden t ht)]

/-- Graph parameterization `u ↦ (u, (k u² - 2 l u + m) / (2 n))` of a parabola `c` (`σ = 0`). -/
noncomputable def parabolaArc (c : CycleCoeffs ℝ) (u : ℝ) : ℝ × ℝ :=
  (u, (c.k * u ^ 2 - 2 * c.l * u + c.m) / (2 * c.n))
theorem parabolaArc_def (c : CycleCoeffs ℝ) (u : ℝ) :
    parabolaArc c u = (u, (c.k * u ^ 2 - 2 * c.l * u + c.m) / (2 * c.n)) := by rfl
@[simp] theorem parabolaArc_fst (c : CycleCoeffs ℝ) (u : ℝ) : (parabolaArc c u).1 = u := by rfl
@[simp] theorem parabolaArc_snd (c : CycleCoeffs ℝ) (u : ℝ) :
    (parabolaArc c u).2 = (c.k * u ^ 2 - 2 * c.l * u + c.m) / (2 * c.n) := by rfl

/-- Exact incidence of `parabolaArc c` with `cycleQuadric 0 c` whenever `c.n ≠ 0`. -/
theorem cycleQuadric_zero_iff_parabolaArc {c : CycleCoeffs ℝ} (hn : c.n ≠ 0) (p : ℝ × ℝ) :
    cycleQuadric 0 c p = 0 ↔ p = parabolaArc c p.1 := by
  rw [cycleQuadric_def, Prod.ext_iff, parabolaArc_fst, parabolaArc_snd, eq_comm (a := p.2),
    div_eq_iff (mul_ne_zero two_ne_zero hn)]
  simp only [true_and, zero_mul, sub_zero]; exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Invariance of `arcLengthEPH 0` along arcs of zero-`σ_c`-radius parabolas in the upper
half-plane (Lemma 5.5, `parabolic1.tex:3278`): under `g ∈ SL(2, ℝ)` (`c u + d ≠ 0` on
`Set.uIcc u₁ u₂`), `parabolaArc c` maps into `c' = transformCycleCoeffs c g` with
`cycleDet σ_c 1 c' = 0` and identical `arcLengthEPH 0`. -/
theorem arcLengthEPH_parabolaArc_moebiusAct (σ_c : ℝ) {c : CycleCoeffs ℝ}
    (hk : c.k ≠ 0) (hn : c.n ≠ 0) (hr : cycleRadiusSq σ_c 1 c = 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {u₁ u₂ : ℝ}
    (hupper : ∀ u ∈ Set.uIcc u₁ u₂, 0 < (parabolaArc c u).2)
    (hden : ∀ u ∈ Set.uIcc u₁ u₂, g.1 1 0 * u + g.1 1 1 ≠ 0) :
    let c' := transformCycleCoeffs c g
    c'.n ≠ 0 ∧ cycleDet σ_c 1 c' = 0 ∧
      (∀ u ∈ Set.uIcc u₁ u₂,
        0 < (moebiusAct 0 g (parabolaArc c u)).2 ∧
        cycleQuadric 0 c' (moebiusAct 0 g (parabolaArc c u)) = 0 ∧
        moebiusAct 0 g (parabolaArc c u) =
          parabolaArc c' (moebiusAct 0 g (parabolaArc c u)).1) ∧
      arcLengthEPH 0 (fun u => moebiusAct 0 g (parabolaArc c u)) u₁ u₂ =
        arcLengthEPH 0 (parabolaArc c) u₁ u₂ ∧
      arcLengthEPH 0 (parabolaArc c')
        (moebiusAct 0 g (parabolaArc c u₁)).1 (moebiusAct 0 g (parabolaArc c u₂)).1 =
        arcLengthEPH 0 (parabolaArc c) u₁ u₂ := by
  intro c'; have hc'_n : c'.n ≠ 0 := by simpa [c'] using hn
  have hdet_c : cycleDet σ_c 1 c = 0 := by
    rw [cycleRadiusSq_def, div_eq_zero_iff] at hr; exact hr.resolve_right (pow_ne_zero 2 hk)
  have hdet_c' : cycleDet σ_c 1 c' = 0 := by
    rw [show c' = transformCycleCoeffs c g from rfl, cycleDet_transformCycleCoeffs, hdet_c]
  have hD_pos : ∀ u ∈ Set.uIcc u₁ u₂, 0 < cliffNormSq (moebiusDenom 0 g (parabolaArc c u)) := by
    intro u hu; rw [cliffNormSq_moebiusDenom, parabolaArc_fst]
    simpa using sq_pos_of_ne_zero (hden u hu)
  have hdiff1 : ∀ d : CycleCoeffs ℝ, ∀ u : ℝ,
      DifferentiableAt ℝ (fun s => (parabolaArc d s).1) u := fun _ _ => differentiableAt_id
  have hdiff2 : ∀ d : CycleCoeffs ℝ, ∀ u : ℝ,
      DifferentiableAt ℝ (fun s => (parabolaArc d s).2) u := fun _ _ => by
    simp only [parabolaArc_snd]; fun_prop
  obtain ⟨himg_up, hlen_comp⟩ := arcLengthEPH_moebiusAct 0 g
    (fun u _ => hdiff1 c u) (fun u _ => hdiff2 c u) hupper hD_pos
  have hinc : ∀ u ∈ Set.uIcc u₁ u₂,
      0 < (moebiusAct 0 g (parabolaArc c u)).2 ∧
      cycleQuadric 0 c' (moebiusAct 0 g (parabolaArc c u)) = 0 ∧
      moebiusAct 0 g (parabolaArc c u) =
        parabolaArc c' (moebiusAct 0 g (parabolaArc c u)).1 := by
    intro u hu
    have hqc : cycleQuadric 0 c (parabolaArc c u) = 0 :=
      (cycleQuadric_zero_iff_parabolaArc hn (parabolaArc c u)).mpr rfl
    have hcov := cycleQuadric_transformCycleCoeffs 0 c g (parabolaArc c u) (hD_pos u hu).ne'
    rw [hqc] at hcov
    have hqc' : cycleQuadric 0 c' (moebiusAct 0 g (parabolaArc c u)) = 0 :=
      (mul_eq_zero.mp hcov).resolve_left (hD_pos u hu).ne'
    exact ⟨himg_up u hu, hqc', (cycleQuadric_zero_iff_parabolaArc hc'_n _).mp hqc'⟩
  refine ⟨hc'_n, hdet_c', hinc, hlen_comp, ?_⟩
  have helem : ∀ d : CycleCoeffs ℝ, ∀ x : ℝ,
      ephLineElement 0 (parabolaArc d x)
        (deriv (fun s => (parabolaArc d s).1) x, deriv (fun s => (parabolaArc d s).2) x) =
      1 / (parabolaArc d x).2 := fun d x => by
    rw [ephLineElement_def, show deriv (fun s => (parabolaArc d s).1) x = 1 by simp]; norm_num
  set φ : ℝ → ℝ := fun u => (moebiusAct 0 g (parabolaArc c u)).1
  set φ' : ℝ → ℝ := fun u => 1 / (g.1 1 0 * u + g.1 1 1) ^ 2
  have hφ_deriv : ∀ u ∈ Set.uIcc u₁ u₂, HasDerivAt φ (φ' u) u := by
    intro u hu
    obtain ⟨hd1, _⟩ := hasDerivAt_moebiusAct_comp 0 g (γ := parabolaArc c)
      (w := (1, deriv (fun s => (parabolaArc c s).2) u))
      (hasDerivAt_id u) (hdiff2 c u).hasDerivAt (hD_pos u hu).ne'
    convert hd1 using 1
    rw [moebiusDerivVec_fst, parabolaArc_fst]; simp only [φ', zero_mul, add_zero, sub_zero]
    field_simp [hden u hu]; ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu => hφ_deriv u (Set.Ioo_subset_Icc_self hu))
    (fun u _ => by simp only [φ']; positivity) (g := fun x => 1 / (parabolaArc c' x).2)
  rw [arcLengthEPH_def, arcLengthEPH_def,
    intervalIntegral.integral_congr (fun x _ => helem c' x),
    intervalIntegral.integral_congr (fun u _ => helem c u), ← hsub]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hsnd_eq : (parabolaArc c' (φ u)).2 =
      (parabolaArc c u).2 / (g.1 1 0 * u + g.1 1 1) ^ 2 := by
    rw [congrArg Prod.snd (hinc u hu).2.2.symm, moebiusAct_snd, parabolaArc_fst]; simp
  simp only [Function.comp_apply, hsnd_eq, φ']; field_simp [hden u hu]

end InvariantArcLength

end Papers.arxiv_math_0512416
