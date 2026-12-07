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

public import Papers.arxiv_math_0512416.ArcLengthPerpendicularity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perpendicularity and Cycle Orthogonality (§5.3)

This module formalizes §5.3 (`parabolic1.tex:3287–3420`) of Vladimir V. Kisil's *Erlangen Program
at Large--1: Geometry of Invariants* (`arXiv:math/0512416`, SIGMA 6 (2010), 076) in Lean under
standard Lean axioms:

1. **Definitions and basic properties (Definition 5.5, Remark 5.6)**: local-extremum
   perpendicularity `IsLocalExtrPerp`, first-order perpendicularity `IsPerpendicular`, Fermat's
   implication `IsLocalExtrPerp.isPerpendicular`, right-scaling invariance, non-symmetry, and
   failure of left-scaling (`perpendicular_not_symm_and_not_scale_left`).
2. **Tangent and cycle-orthogonality characterizations (Lemma 5.6)**: `flatLineCycle A B`, full
   `IsLocalExtrPerp` and `IsPerpendicular` equivalences for `lengthFromCenterSq` (coupled with
   `IsCycleOrthogonal σ_r 1 (flatLineCycle A B) c`) and `lengthFromFocusSq` in both parabolic
   (`σ_r = 0`) and non-parabolic (`σ_r ^ 2 = 1`) regimes (coupled with `IsFocalOrthogonal (-σ_r)`
   and `errata_lemma5_20_focal_counterexample`).
3. **Explicit perpendicular vectors across all four metric families (Lemma 5.7)**:
   - `ephDistSq`: `ephPerpVec`, `ephPencilFactor`, `isPerpendicular_ephDistSq_iff`,
     `isLocalExtrPerp_ephDistSq_of_mul_eq_one`, general second-derivative sufficiency
     `isLocalExtrPerp_of_hasDerivAt_second`, `errata_lemma5_21_1_counterexample`, and the
     cubic-inflection witness `errata_lemma5_21_1_localExtr_counterexample`;
   - `parabolicDistSq`: Galilean perpendicularity `isPerpendicular_parabolicDistSq_iff`;
   - `lengthFromCenterSq`: `isPerpendicular_lengthFromCenterSq_explicit` and
     `errata_lemma5_21_3_counterexample`;
   - `lengthFromFocusSq`: `isPerpendicular_lengthFromFocusSq_explicit` and
     `errata_lemma5_21_4_counterexample`.
4. **Elliptic, parabolic, and hyperbolic geometric specializations (Lemma 5.8, Remark 5.7)**:
   `isPerpendicular_elliptic_same_sig`, `isPerpendicular_parabolic_focus` (with Euclidean
   angle-bisection equivalence and `errata_lemma5_22p_counterexample`), and
   `isPerpendicular_hyperbolic_same_sig` (with unit-bisector characterization along `u = ±v` and
   `errata_lemma5_22h_counterexample`).

## Main declarations

- `Papers.arxiv_math_0512416.IsLocalExtrPerp`, `Papers.arxiv_math_0512416.IsPerpendicular`,
  `Papers.arxiv_math_0512416.flatLineCycle`, `Papers.arxiv_math_0512416.ephPerpVec`.
- `Papers.arxiv_math_0512416.isPerpendicular_lengthFromCenterSq_and_orthogonal`,
  `Papers.arxiv_math_0512416.isPerpendicular_lengthFromFocusSq_and_focalOrthogonal`,
  `Papers.arxiv_math_0512416.isPerpendicular_ephDistSq_iff`,
  `Papers.arxiv_math_0512416.isLocalExtrPerp_ephDistSq_of_mul_eq_one`,
  `Papers.arxiv_math_0512416.isLocalExtrPerp_of_hasDerivAt_second`,
  `Papers.arxiv_math_0512416.isPerpendicular_parabolicDistSq_iff`,
  `Papers.arxiv_math_0512416.isPerpendicular_lengthFromCenterSq_explicit`,
  `Papers.arxiv_math_0512416.isPerpendicular_lengthFromFocusSq_explicit`,
  `Papers.arxiv_math_0512416.isPerpendicular_elliptic_same_sig`,
  `Papers.arxiv_math_0512416.isPerpendicular_parabolic_focus`,
  `Papers.arxiv_math_0512416.isPerpendicular_hyperbolic_same_sig`.

## Source correspondence

- `parabolic1.tex`, §5.3 (Section 5.3, lines 3287–3420).

## Formalization notes

See `README.md#formalization-notes` for documented discrepancies and Lean counterexamples:
`errata_lemma5_20_focal_counterexample`, `errata_lemma5_21_1_counterexample`,
`errata_lemma5_21_1_localExtr_counterexample`, `errata_lemma5_21_3_counterexample`,
`errata_lemma5_21_4_counterexample`, `errata_lemma5_22p_counterexample`, and
`errata_lemma5_22h_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

section PerpendicularityAndOrthogonality

private lemma hasDerivAt_lin_zero (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  convert ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a using 1 <;> [ext t; skip] <;> simp

private lemma hasDerivAt_quad_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c) using 1 <;> [ext t; skip] <;> simp

private lemma isLocalExtr_quad_iff (a b c : ℝ) :
    IsLocalExtr (fun t : ℝ => a + b * t + c * t ^ 2) 0 ↔ b = 0 := by
  constructor
  · intro h
    have hd := h.deriv_eq_zero
    rwa [(hasDerivAt_quad_zero a b c).deriv] at hd
  · rintro rfl
    by_cases hc : 0 ≤ c
    · exact Or.inl (Filter.Eventually.of_forall fun t => by simp; nlinarith [sq_nonneg t])
    · exact Or.inr (Filter.Eventually.of_forall fun t => by simp; nlinarith [sq_nonneg t])

private lemma isLocalExtr_of_sub_eq_sq_mul {f H : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousAt H 0) (hH0 : H 0 ≠ 0)
    (heq : ∀ᶠ t in nhds (0 : ℝ), f t - f 0 = t ^ 2 * C * H t) :
    IsLocalExtr f 0 := by
  rcases lt_or_gt_of_ne hH0 with hneg | hpos
  · have hlt : ∀ᶠ t in nhds (0 : ℝ), H t < 0 := hcont.eventually (gt_mem_nhds hneg)
    rcases le_total C 0 with hC | hC
    · refine Or.inl ?_
      filter_upwards [heq, hlt] with t ht hHt
      nlinarith [sq_nonneg t, mul_nonneg_of_nonpos_of_nonpos hC hHt.le]
    · refine Or.inr ?_
      filter_upwards [heq, hlt] with t ht hHt
      nlinarith [sq_nonneg t, mul_nonpos_of_nonneg_of_nonpos hC hHt.le]
  · have hgt : ∀ᶠ t in nhds (0 : ℝ), 0 < H t := hcont.eventually (lt_mem_nhds hpos)
    rcases le_total C 0 with hC | hC
    · refine Or.inr ?_
      filter_upwards [heq, hgt] with t ht hHt
      nlinarith [sq_nonneg t, mul_nonpos_of_nonpos_of_nonneg hC hHt.le]
    · refine Or.inl ?_
      filter_upwards [heq, hgt] with t ht hHt
      nlinarith [sq_nonneg t, mul_nonneg hC hHt.le]

/-- Local-extremum perpendicularity of directed segment `AB` to direction vector `w` with respect
to a squared distance or length `dSq`, requiring `t ↦ dSq A (B + t • w)` to have a local extremum
at `t = 0` (Definition 5.5, `parabolic1.tex:3295`). -/
def IsLocalExtrPerp (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ) : Prop :=
  IsLocalExtr (fun t : ℝ => dSq A (B.1 + t * w.1, B.2 + t * w.2)) 0
theorem isLocalExtrPerp_def (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ) :
    IsLocalExtrPerp dSq A B w ↔
      IsLocalExtr (fun t : ℝ => dSq A (B.1 + t * w.1, B.2 + t * w.2)) 0 := by rfl

/-- First-order perpendicularity `HasDerivAt (fun t => dSq A (B + t • w)) 0 0` of `AB` to `w`
(Definition 5.5, `parabolic1.tex:3295`), requiring differentiability at `t = 0` so
poles/singularities cannot satisfy perpendicularity via `deriv = 0`. -/
def IsPerpendicular (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ) : Prop :=
  HasDerivAt (fun t : ℝ => dSq A (B.1 + t * w.1, B.2 + t * w.2)) 0 0
theorem isPerpendicular_def (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ) :
    IsPerpendicular dSq A B w ↔
      HasDerivAt (fun t : ℝ => dSq A (B.1 + t * w.1, B.2 + t * w.2)) 0 0 := by rfl

/-- Local-extremum perpendicularity implies first-order perpendicularity at differentiable
points by Fermat's theorem (Definition 5.5, `parabolic1.tex:3295`). -/
theorem IsLocalExtrPerp.isPerpendicular {dSq : ℝ × ℝ → ℝ × ℝ → ℝ} {A B w : ℝ × ℝ}
    (h : IsLocalExtrPerp dSq A B w)
    (hd : DifferentiableAt ℝ (fun t : ℝ => dSq A (B.1 + t * w.1, B.2 + t * w.2)) 0) :
    IsPerpendicular dSq A B w := by
  rw [isLocalExtrPerp_def] at h; rw [isPerpendicular_def]
  convert hd.hasDerivAt using 1
  exact h.deriv_eq_zero.symm

private lemma isLocalExtrPerp_scale_right_imp (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ)
    (r : ℝ) (h : IsLocalExtrPerp dSq A B w) :
    IsLocalExtrPerp dSq A B (r * w.1, r * w.2) := by
  rw [isLocalExtrPerp_def] at h ⊢
  set f : ℝ → ℝ := fun s => dSq A (B.1 + s * w.1, B.2 + s * w.2)
  rw [show (fun t : ℝ => dSq A (B.1 + t * (r * w.1), B.2 + t * (r * w.2))) = fun t => f (r * t)
    from funext fun t => by dsimp only [f]; congr 1; ext <;> ring]
  have hcont : Filter.Tendsto (fun t : ℝ => r * t) (nhds 0) (nhds 0) := by
    convert ((by fun_prop : Continuous fun t : ℝ => r * t).continuousAt (x := 0)).tendsto; simp
  rcases h with hmin | hmax
  · exact Or.inl ((hcont.eventually hmin).mono fun t ht => by simpa [mul_zero] using ht)
  · exact Or.inr ((hcont.eventually hmax).mono fun t ht => by simpa [mul_zero] using ht)

/-- Right-scaling invariance of `IsLocalExtrPerp` in `w` for every nonzero scalar `r ≠ 0`. -/
theorem isLocalExtrPerp_scale_right_iff (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    IsLocalExtrPerp dSq A B (r * w.1, r * w.2) ↔ IsLocalExtrPerp dSq A B w :=
  ⟨fun h => by simpa [inv_mul_cancel_left₀ hr] using
      isLocalExtrPerp_scale_right_imp dSq A B (r * w.1, r * w.2) r⁻¹ h,
    isLocalExtrPerp_scale_right_imp dSq A B w r⟩

/-- Right-scaling invariance of `IsPerpendicular` in `w` for every nonzero scalar `r ≠ 0`. -/
theorem isPerpendicular_scale_right_iff (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    IsPerpendicular dSq A B (r * w.1, r * w.2) ↔ IsPerpendicular dSq A B w := by
  rw [isPerpendicular_def, isPerpendicular_def]
  set f : ℝ → ℝ := fun s => dSq A (B.1 + s * w.1, B.2 + s * w.2)
  have hcomp : ∀ (k : ℝ) (g : ℝ → ℝ), HasDerivAt g 0 0 →
      HasDerivAt (fun t : ℝ => g (k * t)) 0 0 := fun k g hg => by
    have hk : HasDerivAt (fun t : ℝ => k * t) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have hg0 : HasDerivAt g 0 (k * 0) := by simpa [mul_zero] using hg
    have h1 : HasDerivAt (fun t : ℝ => g (k * t)) (0 * k) 0 := hg0.comp 0 hk
    simpa [zero_mul] using h1
  constructor
  · intro h
    have h' := hcomp r⁻¹ (fun t => f (r * t)) (by
      convert h using 1; funext t; dsimp only [f]; congr 1; ext <;> ring)
    convert h' using 1; funext s; simp [mul_inv_cancel_left₀ hr]
  · intro h
    have h' := hcomp r f h
    convert h' using 1; funext t; dsimp only [f]; congr 1; ext <;> ring

/-- Exact directional derivative of `lengthFromCenterSq σ σ_r σ_c` along `t ↦ B + t • w`. -/
theorem hasDerivAt_lengthFromCenterSq_line (σ σ_r σ_c : ℝ) (A B w : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => lengthFromCenterSq σ σ_r σ_c A (B.1 + t * w.1, B.2 + t * w.2))
      (2 * ((B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => A.1 - (B.1 + t * w.1)) (-w.1) 0 :=
    (hasDerivAt_lin_zero B.1 w.1).const_sub A.1
  have h2 := hasDerivAt_lin_zero B.2 w.2
  rw [show (fun t : ℝ => lengthFromCenterSq σ σ_r σ_c A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => (A.1 - (B.1 + t * w.1)) ^ 2 - σ * (B.2 + t * w.2) ^ 2 +
        2 * σ_r * A.2 * (B.2 + t * w.2) - σ_c * A.2 ^ 2 from
    funext fun t => lengthFromCenterSq_def σ σ_r σ_c A (B.1 + t * w.1, B.2 + t * w.2)]
  convert (((h1.pow 2).sub ((h2.pow 2).const_mul σ)).add
    (h2.const_mul (2 * σ_r * A.2))).sub_const (σ_c * A.2 ^ 2) using 1; ring

private lemma isLocalExtrPerp_lengthFromCenterSq_iff (σ σ_r σ_c : ℝ) (A B w : ℝ × ℝ) :
    IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
      (B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2 = 0 := by
  rw [isLocalExtrPerp_def,
    show (fun t : ℝ => lengthFromCenterSq σ σ_r σ_c A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => ((A.1 - B.1) ^ 2 - σ * B.2 ^ 2 + 2 * σ_r * A.2 * B.2 - σ_c * A.2 ^ 2) +
        (2 * ((B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2)) * t +
        (w.1 ^ 2 - σ * w.2 ^ 2) * t ^ 2 from
      funext fun t => by rw [lengthFromCenterSq_def]; ring,
    isLocalExtr_quad_iff, mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Non-symmetry and non-left-linearity of perpendicularity in the upper half-plane (Remark 5.6,
`parabolic1.tex:3302`):
1. At basepoint `A = (0, 1)`, `v₁ = (1, 0)` is perpendicular (in both `IsLocalExtrPerp` and
   `IsPerpendicular`) to `v₂ = (-1, 1)` under `lengthFromCenterSq 0 1 0`, whereas `v₂` is not
   perpendicular to `v₁`.
2. Scaling `v₁` by `r = 2` (`B₂ = A + 2 • v₁ = (2, 1)`) destroys perpendicularity to `v₂`. -/
theorem perpendicular_not_symm_and_not_scale_left :
    let dSq := lengthFromCenterSq 0 1 0
    let A : ℝ × ℝ := (0, 1); let v₁ : ℝ × ℝ := (1, 0); let v₂ : ℝ × ℝ := (-1, 1)
    0 < A.2 ∧ 0 < (A.1 + v₁.1, A.2 + v₁.2).2 ∧ 0 < (A.1 + v₂.1, A.2 + v₂.2).2 ∧
      IsLocalExtrPerp dSq A (A.1 + v₁.1, A.2 + v₁.2) v₂ ∧
      IsPerpendicular dSq A (A.1 + v₁.1, A.2 + v₁.2) v₂ ∧
      ¬ IsPerpendicular dSq A (A.1 + v₂.1, A.2 + v₂.2) v₁ ∧
      ¬ IsLocalExtrPerp dSq A (A.1 + v₂.1, A.2 + v₂.2) v₁ ∧
      ¬ IsPerpendicular dSq A (A.1 + 2 * v₁.1, A.2 + 2 * v₁.2) v₂ ∧
      ¬ IsLocalExtrPerp dSq A (A.1 + 2 * v₁.1, A.2 + 2 * v₁.2) v₂ := by
  intro dSq A v₁ v₂
  have hextr : IsLocalExtrPerp dSq A (A.1 + v₁.1, A.2 + v₁.2) v₂ := by
    rw [isLocalExtrPerp_def]; refine Or.inl (Filter.Eventually.of_forall fun t => ?_)
    simp only [dSq, lengthFromCenterSq_def, A, v₁, v₂]; nlinarith [sq_nonneg t]
  have hn1 : ¬ IsPerpendicular dSq A (A.1 + v₂.1, A.2 + v₂.2) v₁ := by
    rw [isPerpendicular_def]; intro h0
    have h1 := h0.unique (hasDerivAt_lengthFromCenterSq_line 0 1 0 A _ v₁)
    norm_num [A, v₁, v₂] at h1
  have hn2 : ¬ IsPerpendicular dSq A (A.1 + 2 * v₁.1, A.2 + 2 * v₁.2) v₂ := by
    rw [isPerpendicular_def]; intro h0
    have h1 := h0.unique (hasDerivAt_lengthFromCenterSq_line 0 1 0 A _ v₂)
    norm_num [A, v₁, v₂] at h1
  exact ⟨by norm_num [A], by norm_num [A, v₁], by norm_num [A, v₂], hextr,
    hextr.isPerpendicular (hasDerivAt_lengthFromCenterSq_line 0 1 0 A _ v₂).differentiableAt,
    hn1, fun h => hn1 (h.isPerpendicular
      (hasDerivAt_lengthFromCenterSq_line 0 1 0 A _ v₁).differentiableAt),
    hn2, fun h => hn2 (h.isPerpendicular
      (hasDerivAt_lengthFromCenterSq_line 0 1 0 A _ v₂).differentiableAt)⟩

/-- Flat cycle (`k = 0`) representing the straight line through `A` and `B`. -/
def flatLineCycle (A B : ℝ × ℝ) : CycleCoeffs ℝ :=
  ⟨0, B.2 - A.2, -(B.1 - A.1), 2 * (A.1 * B.2 - A.2 * B.1)⟩
theorem flatLineCycle_def (A B : ℝ × ℝ) :
    flatLineCycle A B = ⟨0, B.2 - A.2, -(B.1 - A.1), 2 * (A.1 * B.2 - A.2 * B.1)⟩ := by rfl
@[simp] theorem flatLineCycle_k (A B : ℝ × ℝ) : (flatLineCycle A B).k = 0 := by rfl
@[simp] theorem flatLineCycle_l (A B : ℝ × ℝ) : (flatLineCycle A B).l = B.2 - A.2 := by rfl
@[simp] theorem flatLineCycle_n (A B : ℝ × ℝ) : (flatLineCycle A B).n = -(B.1 - A.1) := by rfl
@[simp] theorem flatLineCycle_m (A B : ℝ × ℝ) :
    (flatLineCycle A B).m = 2 * (A.1 * B.2 - A.2 * B.1) := by rfl

/-- `flatLineCycle A B` passes through both `A` and `B` in every signature `σ`. -/
theorem cycleQuadric_flatLineCycle_endpoints (σ : ℝ) (A B : ℝ × ℝ) :
    cycleQuadric σ (flatLineCycle A B) A = 0 ∧ cycleQuadric σ (flatLineCycle A B) B = 0 := by
  constructor <;> (rw [cycleQuadric_def]; simp; ring)

/-- Centre-perpendicularity and cycle orthogonality (Lemma 5.6,
`parabolic1.tex:3318`): for `σ_r ^ 2 = 1` and `c = cycleFromCenter σ σ_r A B`, both
`IsLocalExtrPerp` and `IsPerpendicular` for `lengthFromCenterSq` coincide with tangency of `w` to
`c` at `B`, `c` passes through `B` with `σ_r`-centre `A`, and `flatLineCycle A B` is
`σ_r`-orthogonal to `c`. -/
theorem isPerpendicular_lengthFromCenterSq_and_orthogonal (σ σ_r σ_c : ℝ) (hσr : σ_r ^ 2 = 1)
    (A B w : ℝ × ℝ) :
    let c := cycleFromCenter σ σ_r A B
    (IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
      (B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2 = 0) ∧
    (IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
      IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B w) ∧
    (IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
      cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0) ∧
    cycleQuadric σ c B = 0 ∧ cycleCenter σ_r c = A ∧
    IsCycleOrthogonal σ_r 1 (flatLineCycle A B) c := by
  intro c; have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  have hextr := isLocalExtrPerp_lengthFromCenterSq_iff σ σ_r σ_c A B w
  have hperp : IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B w ↔
      (B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2 = 0 := by
    have hd := hasDerivAt_lengthFromCenterSq_line σ σ_r σ_c A B w
    rw [isPerpendicular_def]
    exact ⟨fun h0 => by have h := h0.unique hd; linarith,
      fun h0 => by convert hd using 1; linarith⟩
  have htan : cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) =
      (B.1 - A.1) * w.1 + (σ_r * A.2 - σ * B.2) * w.2 := by
    rw [cycleTangentAt_def]; dsimp only [c]; rw [cycleFromCenter_def]
    dsimp only; field_simp [hσr_ne]; linear_combination -A.2 * w.2 * hσr
  have hchar := cycleFromCenter_characterization σ σ_r σ_c hσr A B
  refine ⟨hextr, hextr.trans hperp.symm, hextr.trans (by rw [htan]), hchar.2.1, hchar.1, ?_⟩
  rw [isCycleOrthogonal_iff_coeffs σ_r (one_pow 2)]; dsimp only [c]; rw [cycleFromCenter_def]
  simp only [flatLineCycle_k, flatLineCycle_l, flatLineCycle_n, flatLineCycle_m]
  field_simp [hσr_ne]; ring

/-- Exact directional derivative of `focalParamParabolic` and `lengthFromFocusSq σ 0 σ_c sign`
along `t ↦ B + t • w` when `B.2 ≠ A.2`. -/
theorem hasDerivAt_lengthFromFocusSq_parabolic_line (σ σ_c sign : ℝ) {A B : ℝ × ℝ}
    (hv : B.2 ≠ A.2) (w : ℝ × ℝ) :
    let p := focalParamParabolic σ A B
    HasDerivAt (fun t : ℝ => focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2))
        (((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (B.2 - A.2)) 0 ∧
      HasDerivAt (fun t : ℝ => lengthFromFocusSq σ 0 σ_c sign A (B.1 + t * w.1, B.2 + t * w.2))
        (2 * (-σ_c * p - A.2) * ((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (B.2 - A.2)) 0 := by
  intro p; have hsub : B.2 - A.2 ≠ 0 := sub_ne_zero.mpr hv
  have hnum : HasDerivAt (fun t : ℝ => (B.1 + t * w.1 - A.1) ^ 2 - σ * (B.2 + t * w.2) ^ 2)
      (2 * (B.1 - A.1) * w.1 - 2 * σ * B.2 * w.2) 0 := by
    convert (((hasDerivAt_lin_zero B.1 w.1).sub_const A.1).pow 2).sub
      (((hasDerivAt_lin_zero B.2 w.2).pow 2).const_mul σ) using 1; ring
  have hden : HasDerivAt (fun t : ℝ => 2 * (B.2 + t * w.2 - A.2)) (2 * w.2) 0 :=
    ((hasDerivAt_lin_zero B.2 w.2).sub_const A.2).const_mul 2
  have hp_d : HasDerivAt (fun t : ℝ => focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2))
      (((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (B.2 - A.2)) 0 := by
    rw [show (fun t : ℝ => focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2)) =
        fun t => ((B.1 + t * w.1 - A.1) ^ 2 - σ * (B.2 + t * w.2) ^ 2) /
          (2 * (B.2 + t * w.2 - A.2)) from
      funext fun t => focalParamParabolic_def σ A (B.1 + t * w.1, B.2 + t * w.2)]
    convert hnum.div hden (by simp [hsub]) using 1
    simp only [p, focalParamParabolic_def]; field_simp [hsub]; ring
  refine ⟨hp_d, ?_⟩
  rw [show (fun t : ℝ => lengthFromFocusSq σ 0 σ_c sign A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => -σ_c * focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2) ^ 2 -
        2 * A.2 * focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2) from
    funext fun t => by rw [lengthFromFocusSq_zero, lengthFromFocusFormula_def]; ring]
  have hp0 : focalParamParabolic σ A (B.1 + 0 * w.1, B.2 + 0 * w.2) = p := by simp [p]
  convert ((hp_d.pow 2).const_mul (-σ_c)).sub (hp_d.const_mul (2 * A.2)) using 1
  rw [hp0]; field_simp [hsub]; ring

/-- Exact directional derivative of `focalParam` and `lengthFromFocusSq σ σ_r σ_c sign` along
`t ↦ B + t • w` when `σ_r ^ 2 = 1`, `sign ^ 2 = 1`, and the focal radicand is positive. -/
theorem hasDerivAt_lengthFromFocusSq_nonparabolic_line (σ : ℝ) {σ_r σ_c sign : ℝ}
    (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1) {A B : ℝ × ℝ}
    (hrad : 0 < σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2) (w : ℝ × ℝ) :
    let rad := σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2
    let p := focalParam σ σ_r sign A B
    HasDerivAt (fun t : ℝ => focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2))
        (((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (sign * Real.sqrt rad)) 0 ∧
      HasDerivAt (fun t : ℝ => lengthFromFocusSq σ σ_r σ_c sign A (B.1 + t * w.1, B.2 + t * w.2))
        (2 * ((σ_r - σ_c) * p - A.2) * ((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) /
          (sign * Real.sqrt rad)) 0 := by
  intro rad p
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  have hsign_ne : sign ≠ 0 := fun h0 => by simp [h0] at hsign
  have hrt_ne : Real.sqrt rad ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  set R : ℝ → ℝ := fun t =>
    σ_r * (B.1 + t * w.1 - A.1) ^ 2 + (B.2 + t * w.2 - A.2) ^ 2 - σ * σ_r * (B.2 + t * w.2) ^ 2
  have hR0 : R 0 = rad := by simp [R, rad]
  have hR_d : HasDerivAt R
      (2 * σ_r * (B.1 - A.1) * w.1 + 2 * (B.2 - A.2) * w.2 - 2 * σ * σ_r * B.2 * w.2) 0 := by
    convert ((((hasDerivAt_lin_zero B.1 w.1).sub_const A.1).pow 2).const_mul σ_r |>.add
      (((hasDerivAt_lin_zero B.2 w.2).sub_const A.2).pow 2)).sub
      (((hasDerivAt_lin_zero B.2 w.2).pow 2).const_mul (σ * σ_r)) using 1; ring
  have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt (R t))
      ((σ_r * (B.1 - A.1) * w.1 + (B.2 - A.2) * w.2 - σ * σ_r * B.2 * w.2) /
        Real.sqrt rad) 0 := by
    convert hR_d.sqrt (by rw [hR0]; exact hrad.ne') using 1; rw [hR0]; field_simp [hrt_ne]
  have hp_d : HasDerivAt (fun t : ℝ => focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2))
      (((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (sign * Real.sqrt rad)) 0 := by
    rw [show (fun t : ℝ => focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2)) =
        fun t => σ_r * (-(B.2 + t * w.2 - A.2) + sign * Real.sqrt (R t)) from
      funext fun t => focalParam_def σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2)]
    have hv_d : HasDerivAt (fun t : ℝ => -(B.2 + t * w.2 - A.2)) (-w.2) 0 :=
      HasDerivAt.neg ((hasDerivAt_lin_zero B.2 w.2).sub_const A.2)
    have hsrt : sign * Real.sqrt rad = σ_r * p + B.2 - A.2 := by
      dsimp only [p]; rw [focalParam_def]; dsimp only [rad]
      rw [show σ_r * (σ_r * (-(B.2 - A.2) + sign * Real.sqrt rad)) + B.2 - A.2 =
          (σ_r ^ 2 - 1) * (-(B.2 - A.2) + sign * Real.sqrt rad) + sign * Real.sqrt rad by ring,
        hσr]; ring
    convert (hv_d.add (hsqrt_d.const_mul sign)).const_mul σ_r using 1
    apply mul_right_cancel₀ (mul_ne_zero hsign_ne hrt_ne)
    have heq1 : ((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) / (sign * Real.sqrt rad) *
        (sign * Real.sqrt rad) = (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 :=
      div_mul_cancel₀ _ (mul_ne_zero hsign_ne hrt_ne)
    have heq2 : σ_r * (-w.2 + sign * ((σ_r * (B.1 - A.1) * w.1 + (B.2 - A.2) * w.2 -
        σ * σ_r * B.2 * w.2) / Real.sqrt rad)) * (sign * Real.sqrt rad) =
        σ_r * (-w.2 * (sign * Real.sqrt rad) + sign ^ 2 * (σ_r * (B.1 - A.1) * w.1 +
          (B.2 - A.2) * w.2 - σ * σ_r * B.2 * w.2)) := by field_simp [hrt_ne]
    rw [heq1, heq2, hsrt, hsign, show σ_r * (-w.2 * (σ_r * p + B.2 - A.2) +
        1 * (σ_r * (B.1 - A.1) * w.1 + (B.2 - A.2) * w.2 - σ * σ_r * B.2 * w.2)) =
        σ_r ^ 2 * ((B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2) by ring, hσr, one_mul]
  refine ⟨hp_d, ?_⟩
  rw [show (fun t : ℝ => lengthFromFocusSq σ σ_r σ_c sign A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => (σ_r - σ_c) * focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2) ^ 2 -
        2 * A.2 * focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2) from
    funext fun t => by rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]]
  have hp0 : focalParam σ σ_r sign A (B.1 + 0 * w.1, B.2 + 0 * w.2) = p := by simp [p]
  convert ((hp_d.pow 2).const_mul (σ_r - σ_c)).sub (hp_d.const_mul (2 * A.2)) using 1
  rw [hp0]; field_simp [hsign_ne, hrt_ne]; ring

private lemma isLocalExtrPerp_lengthFromFocusSq_parabolic_iff (σ σ_c sign : ℝ) {A B : ℝ × ℝ}
    (hv : B.2 ≠ A.2) (hfac : -σ_c * focalParamParabolic σ A B - A.2 ≠ 0) (w : ℝ × ℝ) :
    IsLocalExtrPerp (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
      (B.1 - A.1) * w.1 - (σ * B.2 + focalParamParabolic σ A B) * w.2 = 0 := by
  set p := focalParamParabolic σ A B
  have hsub : B.2 - A.2 ≠ 0 := sub_ne_zero.mpr hv
  obtain ⟨hp_d, hf_d⟩ := hasDerivAt_lengthFromFocusSq_parabolic_line σ σ_c sign hv w
  constructor
  · intro hextr
    have hp := hf_d.unique (hextr.isPerpendicular hf_d.differentiableAt)
    rw [div_eq_zero_iff, or_iff_left hsub, mul_eq_zero, mul_eq_zero,
      or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), or_iff_right hfac] at hp
    exact hp
  · intro h0
    set P : ℝ → ℝ := fun t => focalParamParabolic σ A (B.1 + t * w.1, B.2 + t * w.2)
    set D : ℝ → ℝ := fun t => 2 * (B.2 + t * w.2 - A.2)
    set Q : ℝ → ℝ := fun t => -σ_c * (P t + p) - 2 * A.2
    set H : ℝ → ℝ := fun t => Q t / D t
    have hP0 : P 0 = p := by simp [P, p]
    have hD0 : D 0 ≠ 0 := by simp [D, hsub]
    have hQ0 : Q 0 ≠ 0 := by
      have : Q 0 = 2 * (-σ_c * p - A.2) := by simp only [Q, hP0]; ring
      rw [this]; exact mul_ne_zero two_ne_zero hfac
    have hD_cont : ContinuousAt D 0 := (by fun_prop : Continuous D).continuousAt
    have hQ_cont : ContinuousAt Q 0 :=
      ((hp_d.continuousAt.add continuousAt_const).const_mul (-σ_c)).sub continuousAt_const
    have hH_cont : ContinuousAt H 0 := hQ_cont.div hD_cont hD0
    have hH0 : H 0 ≠ 0 := div_ne_zero hQ0 hD0
    have hD_ev : ∀ᶠ t in nhds (0 : ℝ), D t ≠ 0 := hD_cont.eventually_ne hD0
    have hp_eq0 : (B.1 - A.1) ^ 2 - σ * B.2 ^ 2 = p * (2 * (B.2 - A.2)) := by
      simp only [p, focalParamParabolic_def]; field_simp [hsub]
    rw [isLocalExtrPerp_def]
    refine isLocalExtr_of_sub_eq_sq_mul (C := w.1 ^ 2 - σ * w.2 ^ 2) hH_cont hH0 ?_
    filter_upwards [hD_ev] with t hDt
    have hPt_mul : (P t - p) * D t = t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) := by
      have hPt_eq : P t * D t = (B.1 + t * w.1 - A.1) ^ 2 - σ * (B.2 + t * w.2) ^ 2 := by
        simp only [P, D, focalParamParabolic_def]; exact div_mul_cancel₀ _ hDt
      have hdiff : (P t - p) * D t =
          ((B.1 + t * w.1 - A.1) ^ 2 - σ * (B.2 + t * w.2) ^ 2) - p * D t := by
        rw [sub_mul, hPt_eq]
      rw [hdiff]; dsimp only [D]
      linear_combination hp_eq0 + 2 * t * h0
    have hPt_sub : P t - p = t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) / D t :=
      (eq_div_iff hDt).mpr hPt_mul
    have hf0 : lengthFromFocusSq σ 0 σ_c sign A (B.1 + 0 * w.1, B.2 + 0 * w.2) =
        -σ_c * p ^ 2 - 2 * A.2 * p := by
      simp [lengthFromFocusSq_zero, lengthFromFocusFormula_def, p]
    rw [hf0, lengthFromFocusSq_zero, lengthFromFocusFormula_def, zero_sub]
    change (-σ_c * P t ^ 2 - 2 * A.2 * P t) - (-σ_c * p ^ 2 - 2 * A.2 * p) =
      t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) * (Q t / D t)
    have hfac_eq : (-σ_c * P t ^ 2 - 2 * A.2 * P t) - (-σ_c * p ^ 2 - 2 * A.2 * p) =
        (P t - p) * Q t := by simp only [Q]; ring
    rw [hfac_eq, hPt_sub]; ring

private lemma isLocalExtrPerp_lengthFromFocusSq_nonparabolic_iff (σ : ℝ) {σ_r σ_c sign : ℝ}
    (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1) {A B : ℝ × ℝ}
    (hrad : 0 < σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2)
    (hfac : (σ_r - σ_c) * focalParam σ σ_r sign A B - A.2 ≠ 0) (w : ℝ × ℝ) :
    IsLocalExtrPerp (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
      (B.1 - A.1) * w.1 - (σ * B.2 + focalParam σ σ_r sign A B) * w.2 = 0 := by
  set rad := σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2
  set p := focalParam σ σ_r sign A B
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  have hsign_ne : sign ≠ 0 := fun h0 => by simp [h0] at hsign
  have hrt_ne : Real.sqrt rad ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  obtain ⟨hp_d, hf_d⟩ :=
    hasDerivAt_lengthFromFocusSq_nonparabolic_line σ hσr hsign hrad w
  constructor
  · intro hextr
    have hp := hf_d.unique (hextr.isPerpendicular hf_d.differentiableAt)
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hsign_ne hrt_ne), mul_eq_zero, mul_eq_zero,
      or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), or_iff_right hfac] at hp
    exact hp
  · intro h0
    set P : ℝ → ℝ := fun t => focalParam σ σ_r sign A (B.1 + t * w.1, B.2 + t * w.2)
    set R : ℝ → ℝ := fun t =>
      σ_r * (B.1 + t * w.1 - A.1) ^ 2 + (B.2 + t * w.2 - A.2) ^ 2 - σ * σ_r * (B.2 + t * w.2) ^ 2
    set D : ℝ → ℝ := fun t => σ_r * (P t + p) + 2 * (B.2 + t * w.2 - A.2)
    set Q : ℝ → ℝ := fun t => (σ_r - σ_c) * (P t + p) - 2 * A.2
    set H : ℝ → ℝ := fun t => Q t / D t
    have hP0 : P 0 = p := by simp [P, p]
    have hR0 : R 0 = rad := by simp [R, rad]
    have hD0_eq : D 0 = 2 * (sign * Real.sqrt rad) := by
      simp only [D, hP0, zero_mul, add_zero]; dsimp only [p]; rw [focalParam_def]
      change σ_r * (σ_r * (-(B.2 - A.2) + sign * Real.sqrt rad) +
        σ_r * (-(B.2 - A.2) + sign * Real.sqrt rad)) + 2 * (B.2 - A.2) =
        2 * (sign * Real.sqrt rad)
      linear_combination 2 * (-(B.2 - A.2) + sign * Real.sqrt rad) * hσr
    have hD0 : D 0 ≠ 0 := by
      rw [hD0_eq]; exact mul_ne_zero two_ne_zero (mul_ne_zero hsign_ne hrt_ne)
    have hQ0 : Q 0 ≠ 0 := by
      have : Q 0 = 2 * ((σ_r - σ_c) * p - A.2) := by simp only [Q, hP0]; ring
      rw [this]; exact mul_ne_zero two_ne_zero hfac
    have hD_cont : ContinuousAt D 0 :=
      ((hp_d.continuousAt.add continuousAt_const).const_mul σ_r).add
        (by fun_prop : Continuous fun t : ℝ => 2 * (B.2 + t * w.2 - A.2)).continuousAt
    have hQ_cont : ContinuousAt Q 0 :=
      ((hp_d.continuousAt.add continuousAt_const).const_mul (σ_r - σ_c)).sub continuousAt_const
    have hH_cont : ContinuousAt H 0 := hQ_cont.div hD_cont hD0
    have hH0 : H 0 ≠ 0 := div_ne_zero hQ0 hD0
    have hR_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < R t :=
      (by fun_prop : Continuous R).continuousAt.eventually (lt_mem_nhds (by rwa [hR0]))
    have hD_ev : ∀ᶠ t in nhds (0 : ℝ), D t ≠ 0 := hD_cont.eventually_ne hD0
    have hq0 := ((focalParam_satisfies_quadratic σ σ_r σ_c sign A B).1 hσr hsign hrad.le).1
    rw [isLocalExtrPerp_def]
    refine isLocalExtr_of_sub_eq_sq_mul (C := w.1 ^ 2 - σ * w.2 ^ 2) hH_cont hH0 ?_
    filter_upwards [hR_ev, hD_ev] with t hRt hDt
    have hqt := ((focalParam_satisfies_quadratic σ σ_r σ_c sign A
      (B.1 + t * w.1, B.2 + t * w.2)).1 hσr hsign hRt.le).1
    have hPt_mul : (P t - p) * D t = t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) := by
      dsimp only [D]
      linear_combination hqt - hq0 + 2 * t * h0
    have hPt_sub : P t - p = t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) / D t :=
      (eq_div_iff hDt).mpr hPt_mul
    have hf0 : lengthFromFocusSq σ σ_r σ_c sign A (B.1 + 0 * w.1, B.2 + 0 * w.2) =
        (σ_r - σ_c) * p ^ 2 - 2 * A.2 * p := by
      rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]; simp [p]
    rw [hf0, lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]
    change ((σ_r - σ_c) * P t ^ 2 - 2 * A.2 * P t) - ((σ_r - σ_c) * p ^ 2 - 2 * A.2 * p) =
      t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) * (Q t / D t)
    have hfac_eq : ((σ_r - σ_c) * P t ^ 2 - 2 * A.2 * P t) - ((σ_r - σ_c) * p ^ 2 - 2 * A.2 * p) =
        (P t - p) * Q t := by simp only [Q]; ring
    rw [hfac_eq, hPt_sub]; ring

/-- Focus-perpendicularity, tangency to `cycleFromFocus`, and `(-σ_r)`-focal orthogonality of
`flatLineCycle A B` in both the parabolic (`σ_r = 0`) and non-parabolic (`σ_r ^ 2 = 1`) regimes,
tightly coupling `c = cycleFromFocus σ A B p` to the focal parameter `p` of `lengthFromFocusSq`
(Lemma 5.6, `parabolic1.tex:3318`). -/
theorem isPerpendicular_lengthFromFocusSq_and_focalOrthogonal (σ σ_r σ_c sign : ℝ)
    (A B w : ℝ × ℝ) :
    (B.2 ≠ A.2 →
      let p := focalParamParabolic σ A B
      let c := cycleFromFocus σ A B p
      (-σ_c * p - A.2 ≠ 0) →
        cycleQuadric σ c B = 0 ∧
        (p ≠ 0 → cycleFocus 0 c = A) ∧
        (cycleConjCoeffs 0 1 1 c (flatLineCycle A B)).n = 0 ∧
        IsFocalOrthogonal 0 1 1 c (flatLineCycle A B) ∧
        (IsLocalExtrPerp (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
          cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0) ∧
        (IsPerpendicular (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
          cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0) ∧
        (cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0 ↔
          (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 = 0)) ∧
    (σ_r ^ 2 = 1 → sign ^ 2 = 1 →
      0 < σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2 →
      let p := focalParam σ σ_r sign A B
      let c := cycleFromFocus σ A B p
      ((σ_r - σ_c) * p - A.2 ≠ 0) →
        cycleQuadric σ c B = 0 ∧
        (p ≠ 0 → cycleFocus σ_r c = A) ∧
        IsFocalOrthogonal (-σ_r) 1 1 c (flatLineCycle A B) ∧
        (IsLocalExtrPerp (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
          cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0) ∧
        (IsPerpendicular (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
          cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0) ∧
        (cycleTangentAt σ c B (B.1 + w.1, B.2 + w.2) = 0 ↔
          (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 = 0)) := by
  have htan : ∀ p : ℝ, cycleTangentAt σ (cycleFromFocus σ A B p) B (B.1 + w.1, B.2 + w.2) =
      (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 := fun p => by
    rw [cycleTangentAt_def, cycleFromFocus_def]; dsimp only; ring
  have hquad_inc : ∀ p : ℝ, cycleQuadric σ (cycleFromFocus σ A B p) B = 0 := fun p => by
    rw [cycleQuadric_def, cycleFromFocus_def]; dsimp only; ring
  have hconj_n : ∀ s p : ℝ,
      s * p ^ 2 + 2 * (B.2 - A.2) * p - ((B.1 - A.1) ^ 2 - σ * B.2 ^ 2) = 0 →
      (cycleConjCoeffs (-s) 1 1 (cycleFromFocus σ A B p) (flatLineCycle A B)).n = 0 :=
    fun s p hq => by
      simp only [cycleConjCoeffs_n, cycleFromFocus_def, flatLineCycle_k, flatLineCycle_l,
        flatLineCycle_n, flatLineCycle_m]
      linear_combination (B.1 - A.1) * hq
  refine ⟨fun hv => ?_, fun hσr hsign hrad => ?_⟩
  · intro p c hfac
    have hsat := (focalParam_satisfies_quadratic σ 0 σ_c sign A B).2 hv
    have hn0 : (cycleConjCoeffs 0 1 1 c (flatLineCycle A B)).n = 0 := by
      simpa only [neg_zero] using hconj_n 0 p hsat.1
    have hfo : IsFocalOrthogonal 0 1 1 c (flatLineCycle A B) := by
      rw [isFocalOrthogonal_def, isSelfAdjointCycle_def]; exact hn0
    have hextr := isLocalExtrPerp_lengthFromFocusSq_parabolic_iff σ σ_c sign hv hfac w
    have hperp : IsPerpendicular (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
        (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 = 0 := by
      have hd := (hasDerivAt_lengthFromFocusSq_parabolic_line σ σ_c sign hv w).2
      rw [isPerpendicular_def]; constructor
      · intro h0; have h := hd.unique h0
        rw [div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hv), mul_eq_zero, mul_eq_zero,
          or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), or_iff_right hfac] at h
        exact h
      · intro h0; convert hd using 1; rw [h0]; ring
    exact ⟨hquad_inc p, fun hp => (hsat.2 hp).1, hn0, hfo, hextr.trans (by rw [htan]),
      hperp.trans (by rw [htan]), by rw [htan]⟩
  · intro p c hfac
    have hsat := (focalParam_satisfies_quadratic σ σ_r σ_c sign A B).1 hσr hsign hrad.le
    have hn0 : (cycleConjCoeffs (-σ_r) 1 1 c (flatLineCycle A B)).n = 0 :=
      hconj_n σ_r p hsat.1
    have hfo : IsFocalOrthogonal (-σ_r) 1 1 c (flatLineCycle A B) := by
      rw [isFocalOrthogonal_def, isSelfAdjointCycle_def]; exact hn0
    have hsign_ne : sign ≠ 0 := fun h0 => by simp [h0] at hsign
    have hrt_ne : Real.sqrt (σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hrad).ne'
    have hextr := isLocalExtrPerp_lengthFromFocusSq_nonparabolic_iff σ hσr hsign hrad hfac w
    have hperp : IsPerpendicular (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
        (B.1 - A.1) * w.1 - (σ * B.2 + p) * w.2 = 0 := by
      have hd := (hasDerivAt_lengthFromFocusSq_nonparabolic_line σ (σ_c := σ_c) hσr hsign hrad w).2
      rw [isPerpendicular_def]; constructor
      · intro h0; have h := hd.unique h0
        rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hsign_ne hrt_ne), mul_eq_zero, mul_eq_zero,
          or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), or_iff_right hfac] at h
        exact h
      · intro h0; convert hd using 1; rw [h0]; ring
    exact ⟨hquad_inc p, fun hp => (hsat.2 hp).1, hfo, hextr.trans (by rw [htan]),
      hperp.trans (by rw [htan]), by rw [htan]⟩

/-- Counterexample witnessing that focus-perpendicularity corresponds to `(-σ_r)`-focal
orthogonality `IsFocalOrthogonal (-σ_r) 1 1 c L` rather than `σ_r`-focal orthogonality or the
reversed order `L ⊥_f c`: at `σ = 0, σ_r = 1, σ_c = 1, sign = 1`, `A = (0, 1)`, `B = (3, 5)`,
`p = 1`, `c = cycleFromFocus 0 A B p`, `L = flatLineCycle A B`, `w = (-1, -3)`, all incidence,
local-extremum, tangency, and `(-1)`-focal orthogonality properties hold while
`IsFocalOrthogonal 1 1 1 c L`, `IsFocalOrthogonal 1 1 1 L c`, and
`IsFocalOrthogonal (-1) 1 1 L c` all fail. -/
theorem errata_lemma5_20_focal_counterexample :
    let A : ℝ × ℝ := (0, 1); let B : ℝ × ℝ := (3, 5)
    let p := focalParam 0 1 1 A B
    let c := cycleFromFocus 0 A B p
    let L := flatLineCycle A B
    let w : ℝ × ℝ := (-1, -3)
    0 < A.2 ∧ 0 < B.2 ∧ cycleQuadric 0 c B = 0 ∧ cycleFocus 1 c = A ∧
      IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) A B w ∧
      cycleTangentAt 0 c B (B.1 + w.1, B.2 + w.2) = 0 ∧
      IsFocalOrthogonal (-1) 1 1 c L ∧
      ¬ IsFocalOrthogonal 1 1 1 c L ∧
      ¬ IsFocalOrthogonal 1 1 1 L c ∧
      ¬ IsFocalOrthogonal (-1) 1 1 L c := by
  intro A B p c L w
  have hp : focalParam 0 1 1 A B = 1 := by
    simp only [A, B, focalParam_def]
    rw [show (1 : ℝ) * (3 - 0) ^ 2 + (5 - 1) ^ 2 - 0 * 1 * 5 ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hrad : 0 < (1 : ℝ) * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - 0 * 1 * B.2 ^ 2 := by
    norm_num [A, B]
  have hfac : ((1 : ℝ) - 1) * p - A.2 ≠ 0 := by norm_num [A]
  obtain ⟨hq, hfc, hfo, hextr_iff, _, htan_iff⟩ :=
    (isPerpendicular_lengthFromFocusSq_and_focalOrthogonal 0 1 1 1 A B w).2
      (one_pow 2) (one_pow 2) hrad hfac
  have htan0 : cycleTangentAt 0 c B (B.1 + w.1, B.2 + w.2) = 0 := by
    rw [htan_iff, hp]; norm_num [A, B, w]
  refine ⟨by norm_num [A], by norm_num [B], hq, hfc (by rw [hp]; exact one_ne_zero),
    hextr_iff.mpr htan0, htan0, hfo, ?_, ?_, ?_⟩ <;>
  · rw [isFocalOrthogonal_def, isSelfAdjointCycle_def]
    simp only [c, L, p, hp, cycleFromFocus_def, flatLineCycle_k, flatLineCycle_l, flatLineCycle_n,
      flatLineCycle_m, cycleConjCoeffs_n]
    norm_num

/-- Repaired explicit perpendicular vector `(-K₁, K₂)` to `AB` for `ephDistSq σ σ_c` at `B`,
where `A = (u, v)` and `B = (u', v')` (Lemma 5.7(1), `parabolic1.tex:3343`). -/
def ephPerpVec (σ σ_c : ℝ) (A B : ℝ × ℝ) : ℝ × ℝ :=
  (-(σ * (A.2 - B.2) ^ 3 - (A.1 - B.1) ^ 2 * (A.2 + B.2 * (1 - 2 * σ * σ_c))),
   σ_c * (A.1 - B.1) ^ 3 - (A.1 - B.1) * (A.2 - B.2) * (-2 * B.2 + (A.2 + B.2) * σ_c * σ))
theorem ephPerpVec_def (σ σ_c : ℝ) (A B : ℝ × ℝ) :
    ephPerpVec σ σ_c A B =
      (-(σ * (A.2 - B.2) ^ 3 - (A.1 - B.1) ^ 2 * (A.2 + B.2 * (1 - 2 * σ * σ_c))),
       σ_c * (A.1 - B.1) ^ 3 -
         (A.1 - B.1) * (A.2 - B.2) * (-2 * B.2 + (A.2 + B.2) * σ_c * σ)) := by rfl
@[simp] theorem ephPerpVec_fst (σ σ_c : ℝ) (A B : ℝ × ℝ) :
    (ephPerpVec σ σ_c A B).1 =
      -(σ * (A.2 - B.2) ^ 3 - (A.1 - B.1) ^ 2 * (A.2 + B.2 * (1 - 2 * σ * σ_c))) := by rfl
@[simp] theorem ephPerpVec_snd (σ σ_c : ℝ) (A B : ℝ × ℝ) :
    (ephPerpVec σ σ_c A B).2 =
      σ_c * (A.1 - B.1) ^ 3 -
        (A.1 - B.1) * (A.2 - B.2) * (-2 * B.2 + (A.2 + B.2) * σ_c * σ) := by rfl

/-- Auxiliary scalar factor `σ_c (u - u')² - (v - v')² - (1 - σ σ_c) (v² - v'²)` in the
directional derivative of `ephDistSq σ σ_c` at `B = (u', v')`. -/
def ephPencilFactor (σ σ_c : ℝ) (A B : ℝ × ℝ) : ℝ :=
  σ_c * (A.1 - B.1) ^ 2 - (A.2 - B.2) ^ 2 - (1 - σ * σ_c) * (A.2 ^ 2 - B.2 ^ 2)
theorem ephPencilFactor_def (σ σ_c : ℝ) (A B : ℝ × ℝ) :
    ephPencilFactor σ σ_c A B =
      σ_c * (A.1 - B.1) ^ 2 - (A.2 - B.2) ^ 2 - (1 - σ * σ_c) * (A.2 ^ 2 - B.2 ^ 2) := by rfl

/-- Same-signature reduction (`σ * σ_c = 1`): `ephPerpVec σ σ_c A B` factors as the quadratic norm
`(u - u')² - σ (v - v')²` times `(v - v', σ_c (u - u'))` (hence `(v - v', σ (u - u'))` when
`σ ^ 2 = 1`). -/
theorem ephPerpVec_of_mul_eq_one {σ σ_c : ℝ} (hσσ : σ * σ_c = 1) (A B : ℝ × ℝ) :
    ephPerpVec σ σ_c A B =
      (((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (A.2 - B.2),
       ((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (σ_c * (A.1 - B.1))) ∧
    (σ ^ 2 = 1 → ephPerpVec σ σ_c A B =
      (((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (A.2 - B.2),
       ((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (σ * (A.1 - B.1)))) := by
  have h1 : ephPerpVec σ σ_c A B =
      (((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (A.2 - B.2),
       ((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) * (σ_c * (A.1 - B.1))) := by
    ext
    · rw [ephPerpVec_fst]; linear_combination -2 * (A.1 - B.1) ^ 2 * B.2 * hσσ
    · rw [ephPerpVec_snd]; linear_combination -2 * (A.1 - B.1) * (A.2 - B.2) * B.2 * hσσ
  exact ⟨h1, fun hσ2 => by rw [h1, show σ_c = σ by linear_combination σ * hσσ - σ_c * hσ2]⟩

private lemma ortho_vec_iff {a b x y : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    a * x + b * y = 0 ↔ ∃ r : ℝ, (x, y) = (r * (-b), r * a) := by
  constructor
  · intro h; rcases hab with ha | hb
    · refine ⟨y / a, Prod.ext ?_ (div_mul_cancel₀ y ha).symm⟩
      apply mul_left_cancel₀ ha; field_simp [ha]; linarith
    · refine ⟨-x / b, Prod.ext (by field_simp [hb]) ?_⟩
      apply mul_left_cancel₀ hb; field_simp [hb]; linarith
  · rintro ⟨r, hxy⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; ring

/-- Exact directional derivative of `ephDistSq σ σ_c` along `t ↦ B + t • w` when the pencil
denominator `D = (u - u')² σ_c - (v - v')²` is nonzero. -/
theorem hasDerivAt_ephDistSq_line (σ σ_c : ℝ) {A B : ℝ × ℝ}
    (hD : (A.1 - B.1) ^ 2 * σ_c - (A.2 - B.2) ^ 2 ≠ 0) (w : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => ephDistSq σ σ_c A (B.1 + t * w.1, B.2 + t * w.2))
      ((-2 * ephPencilFactor σ σ_c A B / ((A.1 - B.1) ^ 2 * σ_c - (A.2 - B.2) ^ 2) ^ 2) *
        ((ephPerpVec σ σ_c A B).2 * w.1 - (ephPerpVec σ σ_c A B).1 * w.2)) 0 := by
  set D := (A.1 - B.1) ^ 2 * σ_c - (A.2 - B.2) ^ 2
  set du : ℝ → ℝ := fun t => A.1 - (B.1 + t * w.1)
  set dv : ℝ → ℝ := fun t => A.2 - (B.2 + t * w.2)
  set vy : ℝ → ℝ := fun t => B.2 + t * w.2
  have hdu : HasDerivAt du (-w.1) 0 := (hasDerivAt_lin_zero B.1 w.1).const_sub A.1
  have hdv : HasDerivAt dv (-w.2) 0 := (hasDerivAt_lin_zero B.2 w.2).const_sub A.2
  have hvy : HasDerivAt vy w.2 0 := hasDerivAt_lin_zero B.2 w.2
  set Q : ℝ → ℝ := fun t => du t ^ 2 - σ * dv t ^ 2
  set Num : ℝ → ℝ := fun t => (σ_c * Q t + 4 * (1 - σ * σ_c) * A.2 * vy t) * Q t
  set Den : ℝ → ℝ := fun t => du t ^ 2 * σ_c - dv t ^ 2
  have hQ : HasDerivAt Q (-2 * (A.1 - B.1) * w.1 + 2 * σ * (A.2 - B.2) * w.2) 0 := by
    convert (hdu.pow 2).sub ((hdv.pow 2).const_mul σ) using 1; simp only [du, dv]; ring
  have hNum := ((hQ.const_mul σ_c).add (hvy.const_mul (4 * (1 - σ * σ_c) * A.2))).mul hQ
  have hDen : HasDerivAt Den (-2 * (A.1 - B.1) * w.1 * σ_c + 2 * (A.2 - B.2) * w.2) 0 := by
    convert ((hdu.pow 2).mul_const σ_c).sub (hdv.pow 2) using 1; simp only [du, dv]; ring
  have hDen0 : Den 0 = D := by simp [Den, du, dv, D]
  rw [show (fun t : ℝ => ephDistSq σ σ_c A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => Num t / Den t from
    funext fun t => by rw [ephDistSq_def]; simp only [Num, Den, Q, du, dv, vy]; ring]
  convert hNum.div hDen (by rw [hDen0]; exact hD) using 1; rw [hDen0]
  simp only [Pi.add_apply, Pi.mul_apply, Q, du, dv, vy, ephPencilFactor_def,
    ephPerpVec_fst, ephPerpVec_snd]
  field_simp [hD]; ring

/-- Explicit `ephDistSq`-perpendicularity characterization via `ephPerpVec σ σ_c A B`
(Lemma 5.7(1), `parabolic1.tex:3343`). -/
theorem isPerpendicular_ephDistSq_iff (σ σ_c : ℝ) {A B : ℝ × ℝ}
    (hD : (A.1 - B.1) ^ 2 * σ_c - (A.2 - B.2) ^ 2 ≠ 0) (w : ℝ × ℝ) :
    (IsPerpendicular (ephDistSq σ σ_c) A B w ↔
      ephPencilFactor σ σ_c A B = 0 ∨
        (ephPerpVec σ σ_c A B).2 * w.1 - (ephPerpVec σ σ_c A B).1 * w.2 = 0) ∧
    (∀ r : ℝ, IsPerpendicular (ephDistSq σ σ_c) A B
      (r * (ephPerpVec σ σ_c A B).1, r * (ephPerpVec σ σ_c A B).2)) ∧
    (ephPencilFactor σ σ_c A B ≠ 0 → ephPerpVec σ σ_c A B ≠ (0, 0) →
      (IsPerpendicular (ephDistSq σ σ_c) A B w ↔
        ∃ r : ℝ, w = (r * (ephPerpVec σ σ_c A B).1, r * (ephPerpVec σ σ_c A B).2))) := by
  have hiff : ∀ v : ℝ × ℝ, IsPerpendicular (ephDistSq σ σ_c) A B v ↔
      ephPencilFactor σ σ_c A B = 0 ∨
        (ephPerpVec σ σ_c A B).2 * v.1 - (ephPerpVec σ σ_c A B).1 * v.2 = 0 := fun v => by
    have hd := hasDerivAt_ephDistSq_line σ σ_c hD v
    rw [isPerpendicular_def]; constructor
    · intro h0; have h := hd.unique h0
      rw [mul_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hD), mul_eq_zero,
        or_iff_right (by norm_num : (-2 : ℝ) ≠ 0)] at h
      exact h
    · intro h0; convert hd using 1
      rcases h0 with hF | hvec <;> [rw [hF]; rw [hvec]] <;> ring
  refine ⟨hiff w, fun r => (hiff _).mpr (Or.inr (by ring)), fun hF hne => ?_⟩
  have hor : (ephPerpVec σ σ_c A B).2 ≠ 0 ∨ -(ephPerpVec σ σ_c A B).1 ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext <;> [linarith [hall.2]; exact hall.1]
  rw [hiff w, or_iff_right hF, show (ephPerpVec σ σ_c A B).2 * w.1 -
      (ephPerpVec σ σ_c A B).1 * w.2 = (ephPerpVec σ σ_c A B).2 * w.1 +
      (-(ephPerpVec σ σ_c A B).1) * w.2 by ring, ortho_vec_iff hor]
  simp only [neg_neg]

/-- Same-signature (`σ * σ_c = 1`) local-extremum perpendicularity for `ephDistSq σ σ_c`
(Lemma 5.7(1), `parabolic1.tex:3343`):
`IsLocalExtrPerp (ephDistSq σ σ_c) A B w ↔ (A.1 - B.1) * w.1 - σ * (A.2 - B.2) * w.2 = 0`. -/
theorem isLocalExtrPerp_ephDistSq_of_mul_eq_one {σ σ_c : ℝ} (hσσ : σ * σ_c = 1) (A B w : ℝ × ℝ) :
    IsLocalExtrPerp (ephDistSq σ σ_c) A B w ↔
      (A.1 - B.1) * w.1 - σ * (A.2 - B.2) * w.2 = 0 := by
  rw [isLocalExtrPerp_def,
    show (fun t : ℝ => ephDistSq σ σ_c A (B.1 + t * w.1, B.2 + t * w.2)) =
      fun t => ((A.1 - B.1) ^ 2 - σ * (A.2 - B.2) ^ 2) +
        (-2 * ((A.1 - B.1) * w.1 - σ * (A.2 - B.2) * w.2)) * t +
        (w.1 ^ 2 - σ * w.2 ^ 2) * t ^ 2 from
      funext fun t => by rw [ephDistSq_of_mul_eq_one hσσ]; ring,
    isLocalExtr_quad_iff, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℝ) ≠ 0)]

private lemma isLocalMin_of_hasDerivAt_second_pos {f f' : ℝ → ℝ} {d2 : ℝ}
    (hf : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt f (f' t) t) (hf'0 : f' 0 = 0)
    (hf' : HasDerivAt f' d2 0) (hd2 : 0 < d2) : IsLocalMin f 0 := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hf
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * f' t) (nhdsWithin 0 {0}ᶜ) (nhds d2) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hf'
    simpa [hf'0, smul_eq_mul] using h
  have hpos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < t⁻¹ * f' t :=
    hslope.eventually (lt_mem_nhds hd2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hpos_ev
  set δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hderiv_ball : ∀ x : ℝ, |x| < δ → HasDerivAt f (f' x) x := fun x hx =>
    hδ₁ (by simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left _ _))
  have hsign_ball : ∀ x : ℝ, x ≠ 0 → |x| < δ → 0 < x⁻¹ * f' x := fun x hx0 hx =>
    hδ₂ (by simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_right _ _))
      (Set.mem_compl_singleton_iff.mpr hx0)
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have htabs : |t| < δ := by simpa [Real.dist_eq] using ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hcont : ContinuousOn f (Set.Icc t 0) := fun x hx =>
      (hderiv_ball x (abs_lt.mpr ⟨by linarith [hx.1, (abs_lt.mp htabs).1],
        by linarith [hx.2]⟩)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo t 0, HasDerivAt f (f' x) x := fun x hx =>
      hderiv_ball x (abs_lt.mpr ⟨by linarith [hx.1, (abs_lt.mp htabs).1], by linarith [hx.2]⟩)
    obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope f f' ht_neg hcont hdiff
    have hc_abs : |c| < δ := abs_lt.mpr ⟨by linarith [hc.1, (abs_lt.mp htabs).1],
      by linarith [hc.2]⟩
    have hc_sign : 0 < c⁻¹ * f' c := hsign_ball c hc.2.ne hc_abs
    have hfc_neg : f' c < 0 := by
      have hmul := mul_neg_of_pos_of_neg hc_sign hc.2
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc.2.ne, one_mul] at hmul
    have hsub_neg : (f 0 - f t) / (0 - t) < 0 := hslope_c ▸ hfc_neg
    have hden_pos : 0 < 0 - t := by linarith
    have hnum_neg : f 0 - f t < 0 := by
      have := mul_neg_of_neg_of_pos hsub_neg hden_pos
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
    linarith
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc 0 t) := fun x hx =>
      (hderiv_ball x (abs_lt.mpr ⟨by linarith [hx.1],
        by linarith [hx.2, (abs_lt.mp htabs).2]⟩)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (f' x) x := fun x hx =>
      hderiv_ball x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2, (abs_lt.mp htabs).2]⟩)
    obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope f f' ht_pos hcont hdiff
    have hc_abs : |c| < δ := abs_lt.mpr ⟨by linarith [hc.1],
      by linarith [hc.2, (abs_lt.mp htabs).2]⟩
    have hc_sign : 0 < c⁻¹ * f' c := hsign_ball c hc.1.ne' hc_abs
    have hfc_pos : 0 < f' c := by
      have hmul := mul_pos hc_sign hc.1
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc.1.ne', one_mul] at hmul
    have hsub_pos : 0 < (f t - f 0) / (t - 0) := hslope_c ▸ hfc_pos
    have hnum_pos : 0 < f t - f 0 := by
      have := mul_pos hsub_pos ht_pos
      rwa [sub_zero, div_mul_cancel₀ _ ht_pos.ne'] at this
    linarith

/-- Second-derivative test for `IsLocalExtrPerp`: if `t ↦ dSq A (B + t • w)` is differentiable
with derivative `f'` near `0`, `f' 0 = 0`, and `f'` has nonzero derivative `d2` at `0`, then
`IsLocalExtrPerp dSq A B w` holds. -/
theorem isLocalExtrPerp_of_hasDerivAt_second (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) (A B w : ℝ × ℝ)
    {f' : ℝ → ℝ} {d2 : ℝ}
    (hf : ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ => dSq A (B.1 + s * w.1, B.2 + s * w.2)) (f' t) t)
    (hf'0 : f' 0 = 0) (hf' : HasDerivAt f' d2 0) (hd2 : d2 ≠ 0) :
    IsLocalExtrPerp dSq A B w := by
  rw [isLocalExtrPerp_def]
  rcases lt_or_gt_of_ne hd2 with hneg | hpos
  · have hmin := isLocalMin_of_hasDerivAt_second_pos
      (hf.mono fun t ht => ht.neg) (by simp [hf'0]) hf'.neg (neg_pos.mpr hneg)
    exact Or.inr (hmin.mono fun t ht => by simpa using ht)
  · exact Or.inl (isLocalMin_of_hasDerivAt_second_pos hf hf'0 hf' hpos)

/-- Counterexample showing the un-negated cubic vector `(K₁, K₂)` fails both `IsPerpendicular` and
`IsLocalExtrPerp` for `ephDistSq` in both `(-1, -1)` at `A = (0, 1), B = (1, 2)` and `(1, -1)` at
`A = (0, 2), B = (3, 1)` (while `ephPerpVec` satisfies `IsPerpendicular`). -/
theorem errata_lemma5_21_1_counterexample :
    let printed := fun (σ σ_c : ℝ) (A B : ℝ × ℝ) =>
      (σ * (A.2 - B.2) ^ 3 - (A.1 - B.1) ^ 2 * (A.2 + B.2 * (1 - 2 * σ * σ_c)),
       σ_c * (A.1 - B.1) ^ 3 -
         (A.1 - B.1) * (A.2 - B.2) * (-2 * B.2 + (A.2 + B.2) * σ_c * σ))
    IsPerpendicular (ephDistSq (-1) (-1)) (0, 1) (1, 2) (ephPerpVec (-1) (-1) (0, 1) (1, 2)) ∧
      ¬ IsPerpendicular (ephDistSq (-1) (-1)) (0, 1) (1, 2) (printed (-1) (-1) (0, 1) (1, 2)) ∧
      ¬ IsLocalExtrPerp (ephDistSq (-1) (-1)) (0, 1) (1, 2) (printed (-1) (-1) (0, 1) (1, 2)) ∧
      IsPerpendicular (ephDistSq 1 (-1)) (0, 2) (3, 1) (ephPerpVec 1 (-1) (0, 2) (3, 1)) ∧
      ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 2) (3, 1) (printed 1 (-1) (0, 2) (3, 1)) ∧
      ¬ IsLocalExtrPerp (ephDistSq 1 (-1)) (0, 2) (3, 1) (printed 1 (-1) (0, 2) (3, 1)) := by
  intro printed
  have hD1 : ((0 : ℝ) - 1) ^ 2 * (-1) - (1 - 2) ^ 2 ≠ 0 := by norm_num
  have hD2 : ((0 : ℝ) - 3) ^ 2 * (-1) - (2 - 1) ^ 2 ≠ 0 := by norm_num
  have hp1 : IsPerpendicular (ephDistSq (-1) (-1)) (0, 1) (1, 2)
      (ephPerpVec (-1) (-1) (0, 1) (1, 2)) := by
    have h := (isPerpendicular_ephDistSq_iff (-1) (-1) (A := (0, 1)) (B := (1, 2))
      hD1 (0, 0)).2.1 1; rwa [one_mul, one_mul, Prod.mk.eta] at h
  have hn1 : ¬ IsPerpendicular (ephDistSq (-1) (-1)) (0, 1) (1, 2)
      (printed (-1) (-1) (0, 1) (1, 2)) := by
    rw [(isPerpendicular_ephDistSq_iff (-1) (-1) hD1 (printed (-1) (-1) (0, 1) (1, 2))).1,
      ephPencilFactor_def, ephPerpVec_fst, ephPerpVec_snd]; dsimp only [printed]; norm_num
  have hp2 : IsPerpendicular (ephDistSq 1 (-1)) (0, 2) (3, 1)
      (ephPerpVec 1 (-1) (0, 2) (3, 1)) := by
    have h := (isPerpendicular_ephDistSq_iff 1 (-1) (A := (0, 2)) (B := (3, 1))
      hD2 (0, 0)).2.1 1; rwa [one_mul, one_mul, Prod.mk.eta] at h
  have hn2 : ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 2) (3, 1)
      (printed 1 (-1) (0, 2) (3, 1)) := by
    rw [(isPerpendicular_ephDistSq_iff 1 (-1) hD2 (printed 1 (-1) (0, 2) (3, 1))).1,
      ephPencilFactor_def, ephPerpVec_fst, ephPerpVec_snd]; dsimp only [printed]; norm_num
  exact ⟨hp1, hn1,
    fun h => hn1 (h.isPerpendicular (hasDerivAt_ephDistSq_line (-1) (-1) hD1 _).differentiableAt),
    hp2, hn2,
    fun h => hn2 (h.isPerpendicular (hasDerivAt_ephDistSq_line 1 (-1) hD2 _).differentiableAt)⟩

/-- Counterexample showing that for mixed-signature `ephDistSq 1 0`, first-order perpendicularity
`IsPerpendicular` along `w = ephPerpVec 1 0 A B` can occur at a strict cubic inflection point
where `IsLocalExtrPerp` fails: at `A = (0, 1)`, `B = (1/6, 3/2)`, `w = (7/36, 1/4)`, the
difference along `t ↦ B + t • w` equals `32 * t ^ 3 / (81 * (t + 2) ^ 2)`. -/
theorem errata_lemma5_21_1_localExtr_counterexample :
    let A : ℝ × ℝ := (0, 1); let B : ℝ × ℝ := (1 / 6, 3 / 2)
    let w := ephPerpVec 1 0 A B
    0 < A.2 ∧ 0 < B.2 ∧ (A.1 - B.1) ^ 2 * 0 - (A.2 - B.2) ^ 2 ≠ 0 ∧
      ephPencilFactor 1 0 A B ≠ 0 ∧ w = (7 / 36, 1 / 4) ∧
      IsPerpendicular (ephDistSq 1 0) A B w ∧
      (∀ t : ℝ, t + 2 ≠ 0 →
        ephDistSq 1 0 A (B.1 + t * w.1, B.2 + t * w.2) - ephDistSq 1 0 A B =
          32 * t ^ 3 / (81 * (t + 2) ^ 2)) ∧
      ¬ IsLocalExtrPerp (ephDistSq 1 0) A B w := by
  intro A B w
  have hD : (A.1 - B.1) ^ 2 * 0 - (A.2 - B.2) ^ 2 ≠ 0 := by norm_num [A, B]
  have hF : ephPencilFactor 1 0 A B ≠ 0 := by rw [ephPencilFactor_def]; norm_num [A, B]
  have hw : w = (7 / 36, 1 / 4) := by
    ext <;> simp only [w, ephPerpVec_fst, ephPerpVec_snd, A, B] <;> norm_num
  have hperp : IsPerpendicular (ephDistSq 1 0) A B w := by
    have h := (isPerpendicular_ephDistSq_iff 1 0 (A := A) (B := B) hD (0, 0)).2.1 1
    rwa [one_mul, one_mul, Prod.mk.eta] at h
  have hdiff : ∀ t : ℝ, t + 2 ≠ 0 →
      ephDistSq 1 0 A (B.1 + t * w.1, B.2 + t * w.2) - ephDistSq 1 0 A B =
        32 * t ^ 3 / (81 * (t + 2) ^ 2) := fun t ht => by
    rw [hw, ephDistSq_def, ephDistSq_def]; dsimp only [A, B]
    have hden_eq : ((0 : ℝ) - (1 / 6 + t * (7 / 36))) ^ 2 * 0 -
        (1 - (3 / 2 + t * (1 / 4))) ^ 2 = -((t + 2) ^ 2 / 16) := by ring
    rw [hden_eq]; field_simp [ht]; ring
  have hnot_extr : ¬ IsLocalExtrPerp (ephDistSq 1 0) A B w := by
    rw [isLocalExtrPerp_def]
    rintro (hmin | hmax)
    · obtain ⟨δ, hδ, hle⟩ := Metric.eventually_nhds_iff.mp hmin
      set t := -min (δ / 2) 1
      have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) one_pos)
      have ht_ball : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hδ) one_pos)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have ht_add : 0 < t + 2 := by
        have : min (δ / 2) 1 ≤ 1 := min_le_right _ _
        dsimp only [t]; linarith
      have hge : 0 ≤ ephDistSq 1 0 A (B.1 + t * w.1, B.2 + t * w.2) - ephDistSq 1 0 A B := by
        have := hle ht_ball; simp only [zero_mul, add_zero, Prod.mk.eta] at this; linarith
      rw [hdiff t ht_add.ne'] at hge
      have ht3_neg : t ^ 3 < 0 := by nlinarith [sq_pos_of_neg ht_neg]
      have hneg : 32 * t ^ 3 / (81 * (t + 2) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ht3_neg)
          (mul_pos (by norm_num) (sq_pos_of_pos ht_add))
      linarith
    · obtain ⟨δ, hδ, hge⟩ := Metric.eventually_nhds_iff.mp hmax
      set t := min (δ / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hδ) one_pos
      have ht_ball : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have ht_add : 0 < t + 2 := by linarith
      have hle : ephDistSq 1 0 A (B.1 + t * w.1, B.2 + t * w.2) - ephDistSq 1 0 A B ≤ 0 := by
        have := hge ht_ball; simp only [zero_mul, add_zero, Prod.mk.eta] at this; linarith
      rw [hdiff t ht_add.ne'] at hle
      have hpos : 0 < 32 * t ^ 3 / (81 * (t + 2) ^ 2) :=
        div_pos (mul_pos (by norm_num) (pow_pos ht_pos 3))
          (mul_pos (by norm_num) (sq_pos_of_pos ht_add))
      linarith
  exact ⟨by norm_num [A], by norm_num [B], hD, hF, hw, hperp, hdiff, hnot_extr⟩

/-- Galilean perpendicularity for `parabolicDistSq` (Lemma 5.7(2), `parabolic1.tex:3356`; Remark
5.7,
`parabolic1.tex:3407`): when `A.1 ≠ B.1`, both `IsPerpendicular` and `IsLocalExtrPerp` hold iff
`w` is vertical (`w = (0, s)`). -/
theorem isPerpendicular_parabolicDistSq_iff (A B w : ℝ × ℝ) :
    (IsPerpendicular parabolicDistSq A B w ↔ (A.1 - B.1) * w.1 = 0) ∧
      (A.1 ≠ B.1 →
        (IsPerpendicular parabolicDistSq A B w ↔ ∃ s : ℝ, w = (0, s)) ∧
        (IsLocalExtrPerp parabolicDistSq A B w ↔ ∃ s : ℝ, w = (0, s))) := by
  have hd : HasDerivAt (fun t : ℝ => parabolicDistSq A (B.1 + t * w.1, B.2 + t * w.2))
      (-2 * (A.1 - B.1) * w.1) 0 := by
    rw [show (fun t : ℝ => parabolicDistSq A (B.1 + t * w.1, B.2 + t * w.2)) =
        fun t => (A.1 - (B.1 + t * w.1)) ^ 2 from funext fun t => parabolicDistSq_def _ _]
    convert ((hasDerivAt_lin_zero B.1 w.1).const_sub A.1).pow 2 using 1; ring
  have hiff : IsPerpendicular parabolicDistSq A B w ↔ (A.1 - B.1) * w.1 = 0 := by
    rw [isPerpendicular_def]; constructor
    · intro h0; have h := hd.unique h0
      rw [mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℝ) ≠ 0),
        ← mul_eq_zero] at h
      exact h
    · intro h0; convert hd using 1; linear_combination 2 * h0
  refine ⟨hiff, fun hne => ?_⟩
  have hp_iff : IsPerpendicular parabolicDistSq A B w ↔ ∃ s : ℝ, w = (0, s) := by
    rw [hiff, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hne)]
    exact ⟨fun hw1 => ⟨w.2, Prod.ext hw1 rfl⟩, fun ⟨s, hs⟩ => by simp [hs]⟩
  refine ⟨hp_iff, ⟨fun hextr => hp_iff.mp (hextr.isPerpendicular hd.differentiableAt),
    fun ⟨s, hs⟩ => ?_⟩⟩
  rw [isLocalExtrPerp_def, hs]
  exact Or.inl (Filter.Eventually.of_forall fun t => by simp [parabolicDistSq_def])

/-- Explicit `lengthFromCenterSq`-perpendicularity in both `IsLocalExtrPerp` and
`IsPerpendicular` (Lemma 5.7(3), `parabolic1.tex:3343`): multiples of
`(σ_r v - σ v', u - u')`. -/
theorem isPerpendicular_lengthFromCenterSq_explicit (σ σ_r σ_c : ℝ) (A B w : ℝ × ℝ) :
    ((IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
        (A.1 - B.1) * w.1 + (σ * B.2 - σ_r * A.2) * w.2 = 0) ∧
      (IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B w ↔
        (A.1 - B.1) * w.1 + (σ * B.2 - σ_r * A.2) * w.2 = 0)) ∧
    (∀ r : ℝ,
      IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B
        (r * (σ_r * A.2 - σ * B.2), r * (A.1 - B.1)) ∧
      IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B
        (r * (σ_r * A.2 - σ * B.2), r * (A.1 - B.1))) ∧
    ((A.1 - B.1 ≠ 0 ∨ σ * B.2 - σ_r * A.2 ≠ 0) →
      (IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B w ↔
        ∃ r : ℝ, w = (r * (σ_r * A.2 - σ * B.2), r * (A.1 - B.1))) ∧
      (IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B w ↔
        ∃ r : ℝ, w = (r * (σ_r * A.2 - σ * B.2), r * (A.1 - B.1)))) := by
  have heq : ∀ v : ℝ × ℝ, ((B.1 - A.1) * v.1 + (σ_r * A.2 - σ * B.2) * v.2 = 0) ↔
      ((A.1 - B.1) * v.1 + (σ * B.2 - σ_r * A.2) * v.2 = 0) :=
    fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have hextr : ∀ v : ℝ × ℝ, IsLocalExtrPerp (lengthFromCenterSq σ σ_r σ_c) A B v ↔
      (A.1 - B.1) * v.1 + (σ * B.2 - σ_r * A.2) * v.2 = 0 := fun v =>
    (isLocalExtrPerp_lengthFromCenterSq_iff σ σ_r σ_c A B v).trans (heq v)
  have hperp : ∀ v : ℝ × ℝ, IsPerpendicular (lengthFromCenterSq σ σ_r σ_c) A B v ↔
      (A.1 - B.1) * v.1 + (σ * B.2 - σ_r * A.2) * v.2 = 0 := fun v => by
    have hd := hasDerivAt_lengthFromCenterSq_line σ σ_r σ_c A B v
    rw [isPerpendicular_def]
    exact ⟨fun h0 => by have h := h0.unique hd; linarith,
      fun h0 => by convert hd using 1; linarith⟩
  refine ⟨⟨hextr w, hperp w⟩,
    fun r => ⟨(hextr _).mpr (by ring), (hperp _).mpr (by ring)⟩, fun hne => ?_⟩
  have hvec := ortho_vec_iff (x := w.1) (y := w.2) hne
  rw [show -(σ * B.2 - σ_r * A.2) = σ_r * A.2 - σ * B.2 by ring] at hvec
  exact ⟨(hextr w).trans hvec, (hperp w).trans hvec⟩

/-- Counterexample showing `(σ v' - σ_r v, u - u')` fails both `IsPerpendicular` and
`IsLocalExtrPerp` for `lengthFromCenterSq (-1) (-1) (-1)` at `A = (0, 1), B = (1, 2)`. -/
theorem errata_lemma5_21_3_counterexample :
    let A : ℝ × ℝ := (0, 1); let B : ℝ × ℝ := (1, 2)
    let w_printed : ℝ × ℝ := ((-1 : ℝ) * B.2 - (-1) * A.2, A.1 - B.1)
    let w_repaired : ℝ × ℝ := ((-1 : ℝ) * A.2 - (-1) * B.2, A.1 - B.1)
    0 < A.2 ∧ 0 < B.2 ∧
      IsLocalExtrPerp (lengthFromCenterSq (-1) (-1) (-1)) A B w_repaired ∧
      IsPerpendicular (lengthFromCenterSq (-1) (-1) (-1)) A B w_repaired ∧
      ¬ IsPerpendicular (lengthFromCenterSq (-1) (-1) (-1)) A B w_printed ∧
      ¬ IsLocalExtrPerp (lengthFromCenterSq (-1) (-1) (-1)) A B w_printed := by
  intro A B w_printed w_repaired
  have he : IsLocalExtrPerp (lengthFromCenterSq (-1) (-1) (-1)) A B w_repaired := by
    rw [(isPerpendicular_lengthFromCenterSq_explicit (-1) (-1) (-1) A B w_repaired).1.1]
    norm_num [A, B, w_repaired]
  have hn : ¬ IsPerpendicular (lengthFromCenterSq (-1) (-1) (-1)) A B w_printed := by
    rw [(isPerpendicular_lengthFromCenterSq_explicit (-1) (-1) (-1) A B w_printed).1.2]
    norm_num [A, B, w_printed]
  exact ⟨by norm_num [A], by norm_num [B], he,
    he.isPerpendicular (hasDerivAt_lengthFromCenterSq_line (-1) (-1) (-1) A B _).differentiableAt,
    hn, fun h => hn (h.isPerpendicular
      (hasDerivAt_lengthFromCenterSq_line (-1) (-1) (-1) A B _).differentiableAt)⟩

/-- Explicit `lengthFromFocusSq`-perpendicularity in both `IsLocalExtrPerp` and `IsPerpendicular`
(Lemma 5.7(4),
`parabolic1.tex:3365`): multiples of `(-(σ v' + p), u - u')` in both `σ_r = 0` and `σ_r ^ 2 = 1`
regimes. -/
theorem isPerpendicular_lengthFromFocusSq_explicit (σ σ_r σ_c sign : ℝ) (A B w : ℝ × ℝ) :
    (B.2 ≠ A.2 →
      let p := focalParamParabolic σ A B
      (-σ_c * p - A.2 ≠ 0) → (A.1 - B.1 ≠ 0 ∨ σ * B.2 + p ≠ 0) →
        (IsLocalExtrPerp (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
          ∃ r : ℝ, w = (r * (-(σ * B.2 + p)), r * (A.1 - B.1))) ∧
        (IsPerpendicular (lengthFromFocusSq σ 0 σ_c sign) A B w ↔
          ∃ r : ℝ, w = (r * (-(σ * B.2 + p)), r * (A.1 - B.1)))) ∧
    (σ_r ^ 2 = 1 → sign ^ 2 = 1 →
      0 < σ_r * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - σ * σ_r * B.2 ^ 2 →
      let p := focalParam σ σ_r sign A B
      ((σ_r - σ_c) * p - A.2 ≠ 0) → (A.1 - B.1 ≠ 0 ∨ σ * B.2 + p ≠ 0) →
        (IsLocalExtrPerp (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
          ∃ r : ℝ, w = (r * (-(σ * B.2 + p)), r * (A.1 - B.1))) ∧
        (IsPerpendicular (lengthFromFocusSq σ σ_r σ_c sign) A B w ↔
          ∃ r : ℝ, w = (r * (-(σ * B.2 + p)), r * (A.1 - B.1)))) := by
  have heq : ∀ q : ℝ, ((B.1 - A.1) * w.1 - (σ * B.2 + q) * w.2 = 0) ↔
      ((A.1 - B.1) * w.1 + (σ * B.2 + q) * w.2 = 0) :=
    fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨fun hv => ?_, fun hσr hsign hrad => ?_⟩
  · intro p hfac hne
    obtain ⟨_, _, _, _, hextr, hperp, htan⟩ :=
      (isPerpendicular_lengthFromFocusSq_and_focalOrthogonal σ 0 σ_c sign A B w).1 hv hfac
    exact ⟨hextr.trans (htan.trans ((heq p).trans (ortho_vec_iff hne))),
      hperp.trans (htan.trans ((heq p).trans (ortho_vec_iff hne)))⟩
  · intro p hfac hne
    obtain ⟨_, _, _, hextr, hperp, htan⟩ :=
      (isPerpendicular_lengthFromFocusSq_and_focalOrthogonal σ σ_r σ_c sign A B w).2
        hσr hsign hrad hfac
    exact ⟨hextr.trans (htan.trans ((heq p).trans (ortho_vec_iff hne))),
      hperp.trans (htan.trans ((heq p).trans (ortho_vec_iff hne)))⟩

/-- Counterexample showing `(σ v' + p, u - u')` fails both `IsPerpendicular` and `IsLocalExtrPerp`
for `lengthFromFocusSq` in both `σ_r = 0` (`(0, 1), (2, 2)`) and `σ_r = 1` (`(0, 1), (3, 5)`). -/
theorem errata_lemma5_21_4_counterexample :
    let p₀ := focalParamParabolic 0 (0, 1) (2, 2); let p₁ := focalParam 0 1 1 (0, 1) (3, 5)
    let w₀_pr : ℝ × ℝ := (0 * 2 + p₀, 0 - 2); let w₀_rep : ℝ × ℝ := (-(0 * 2 + p₀), 0 - 2)
    let w₁_pr : ℝ × ℝ := (0 * 5 + p₁, 0 - 3); let w₁_rep : ℝ × ℝ := (-(0 * 5 + p₁), 0 - 3)
    IsLocalExtrPerp (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_rep ∧
      IsPerpendicular (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_rep ∧
      ¬ IsPerpendicular (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_pr ∧
      ¬ IsLocalExtrPerp (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_pr ∧
      IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_rep ∧
      IsPerpendicular (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_rep ∧
      ¬ IsPerpendicular (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_pr ∧
      ¬ IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_pr := by
  intro p₀ p₁ w₀_pr w₀_rep w₁_pr w₁_rep
  have hp₀ : focalParamParabolic 0 (0, 1) (2, 2) = 2 := by rw [focalParamParabolic_def]; norm_num
  have hp₁ : focalParam 0 1 1 (0, 1) (3, 5) = 1 := by
    rw [focalParam_def, show (1 : ℝ) * (3 - 0) ^ 2 + (5 - 1) ^ 2 - 0 * 1 * 5 ^ 2 = 5 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hiff0 := isPerpendicular_lengthFromFocusSq_explicit 0 0 1 1 (0, 1) (2, 2)
  have hok0 : IsLocalExtrPerp (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_rep := by
    rw [((hiff0 w₀_rep).1 (by norm_num) (by dsimp only; rw [hp₀]; norm_num)
      (Or.inl (by norm_num))).1]
    exact ⟨1, by dsimp only [w₀_rep, p₀]; simp⟩
  have hno0 : ¬ IsPerpendicular (lengthFromFocusSq 0 0 1 1) (0, 1) (2, 2) w₀_pr := by
    rw [((hiff0 w₀_pr).1 (by norm_num) (by dsimp only; rw [hp₀]; norm_num)
      (Or.inl (by norm_num))).2]
    rintro ⟨r, hr⟩; obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    dsimp only [w₀_pr, p₀] at h1 h2; rw [hp₀] at h1; linarith
  have hiff1 := isPerpendicular_lengthFromFocusSq_explicit 0 1 1 1 (0, 1) (3, 5)
  have hok1 : IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_rep := by
    rw [((hiff1 w₁_rep).2 (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; rw [hp₁]; norm_num) (Or.inl (by norm_num))).1]
    exact ⟨1, by dsimp only [w₁_rep, p₁]; simp⟩
  have hno1 : ¬ IsPerpendicular (lengthFromFocusSq 0 1 1 1) (0, 1) (3, 5) w₁_pr := by
    rw [((hiff1 w₁_pr).2 (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; rw [hp₁]; norm_num) (Or.inl (by norm_num))).2]
    rintro ⟨r, hr⟩; obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    dsimp only [w₁_pr, p₁] at h1 h2; rw [hp₁] at h1; linarith
  exact ⟨hok0, hok0.isPerpendicular
      (hasDerivAt_lengthFromFocusSq_parabolic_line 0 1 1 (by norm_num) _).2.differentiableAt,
    hno0, fun h => hno0 (h.isPerpendicular
      (hasDerivAt_lengthFromFocusSq_parabolic_line 0 1 1 (by norm_num) _).2.differentiableAt),
    hok1, hok1.isPerpendicular
      (hasDerivAt_lengthFromFocusSq_nonparabolic_line 0 (one_pow 2) (one_pow 2)
        (by norm_num) _).2.differentiableAt,
    hno1, fun h => hno1 (h.isPerpendicular
      (hasDerivAt_lengthFromFocusSq_nonparabolic_line 0 (one_pow 2) (one_pow 2)
        (by norm_num) _).2.differentiableAt)⟩

/-- Elliptic same-signature specialization (`σ = -1, σ_c = -1`): `u * u' + v * v' = 0`
(Lemma 5.8(e), `parabolic1.tex:3382`). -/
theorem isPerpendicular_elliptic_same_sig (A : ℝ × ℝ) (u v u' v' : ℝ) :
    (IsPerpendicular (ephDistSq (-1) (-1)) A (A.1 + u, A.2 + v) (u', v') ↔
      u * u' + v * v' = 0) ∧
    (IsLocalExtrPerp (ephDistSq (-1) (-1)) A (A.1 + u, A.2 + v) (u', v') ↔
      u * u' + v * v' = 0) := by
  have hextr := isLocalExtrPerp_ephDistSq_of_mul_eq_one (σ := -1) (σ_c := -1) (by norm_num)
    A (A.1 + u, A.2 + v) (u', v')
  have heq : ((A.1 - (A.1 + u)) * u' - (-1 : ℝ) * (A.2 - (A.2 + v)) * v' = 0) ↔
      u * u' + v * v' = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  have hextr' : IsLocalExtrPerp (ephDistSq (-1) (-1)) A (A.1 + u, A.2 + v) (u', v') ↔
      u * u' + v * v' = 0 := hextr.trans heq
  have hfn : (fun t : ℝ => ephDistSq (-1) (-1) A (A.1 + u + t * u', A.2 + v + t * v')) =
      fun t => (u ^ 2 + v ^ 2) + (2 * (u * u' + v * v')) * t + (u' ^ 2 + v' ^ 2) * t ^ 2 := by
    funext t; rw [ephDistSq_of_mul_eq_one (by norm_num)]; dsimp only; ring
  have hd : HasDerivAt (fun t : ℝ => ephDistSq (-1) (-1) A (A.1 + u + t * u', A.2 + v + t * v'))
      (2 * (u * u' + v * v')) 0 := by rw [hfn]; exact hasDerivAt_quad_zero _ _ _
  have hp_iff : IsPerpendicular (ephDistSq (-1) (-1)) A (A.1 + u, A.2 + v) (u', v') ↔
      u * u' + v * v' = 0 := by
    rw [isPerpendicular_def]; dsimp only; constructor
    · intro h0; have h := h0.unique hd; linarith
    · intro h0; convert hd using 1; linarith
  exact ⟨hp_iff, hextr'⟩

/-- Parabolic focus-perpendicularity (`σ = 0, σ_r = 1, σ_c = 1, sign = 1`) for `A.2 ≠ 0` and
`(u, v) ≠ (0, 0)` (Lemma 5.8(p), Eq. (5.12),
Lemma 5.8, `parabolic1.tex:3392`): `focalParam 0 1 1 A B = √(u² + v²) - v`, both
`IsLocalExtrPerp` and `IsPerpendicular` hold iff `u' * u - v' * (√(u² + v²) - v) = 0`, which is
equivalent to the Euclidean angle-bisection relation `(u' * u + v' * v) / √(u² + v²) = v'` (so
`(u', v')` bisects the Euclidean angle between `AB = (u, v)` and the vertical direction `(0, 1)`).
-/
theorem isPerpendicular_parabolic_focus {A : ℝ × ℝ} (hA : A.2 ≠ 0) {u v : ℝ}
    (huv : (u, v) ≠ (0, 0)) (u' v' : ℝ) :
    let B : ℝ × ℝ := (A.1 + u, A.2 + v)
    focalParam 0 1 1 A B = Real.sqrt (u ^ 2 + v ^ 2) - v ∧
      (IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) A B (u', v') ↔
        u' * u - v' * (Real.sqrt (u ^ 2 + v ^ 2) - v) = 0) ∧
      (IsPerpendicular (lengthFromFocusSq 0 1 1 1) A B (u', v') ↔
        u' * u - v' * (Real.sqrt (u ^ 2 + v ^ 2) - v) = 0) ∧
      (u' * u - v' * (Real.sqrt (u ^ 2 + v ^ 2) - v) = 0 ↔
        (u' * u + v' * v) / Real.sqrt (u ^ 2 + v ^ 2) = v') := by
  intro B; have hpos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hle; push Not at hle
    exact huv (Prod.ext (by nlinarith [sq_nonneg u, sq_nonneg v])
      (by nlinarith [sq_nonneg u, sq_nonneg v]))
  have hrt_ne : Real.sqrt (u ^ 2 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hrad : 0 < (1 : ℝ) * (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - 0 * 1 * B.2 ^ 2 := by
    simpa [B] using hpos
  have hp_eq : focalParam 0 1 1 A B = Real.sqrt (u ^ 2 + v ^ 2) - v := by
    rw [focalParam_def]; simp only [B, add_sub_cancel_left, one_mul, zero_mul, sub_zero]; ring
  have hfac : ((1 : ℝ) - 1) * focalParam 0 1 1 A B - A.2 ≠ 0 := by simpa
  obtain ⟨_, _, _, hextr, hperp, htan⟩ :=
    (isPerpendicular_lengthFromFocusSq_and_focalOrthogonal 0 1 1 1 A B (u', v')).2
      (one_pow 2) (one_pow 2) hrad hfac
  have heq : ((B.1 - A.1) * u' - (0 * B.2 + focalParam 0 1 1 A B) * v' = 0) ↔
      u' * u - v' * (Real.sqrt (u ^ 2 + v ^ 2) - v) = 0 := by
    rw [hp_eq]; simp only [B, add_sub_cancel_left, zero_mul, zero_add]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hbis : u' * u - v' * (Real.sqrt (u ^ 2 + v ^ 2) - v) = 0 ↔
      (u' * u + v' * v) / Real.sqrt (u ^ 2 + v ^ 2) = v' := by
    rw [div_eq_iff hrt_ne]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  exact ⟨hp_eq, hextr.trans (htan.trans heq), hperp.trans (htan.trans heq), hbis⟩

/-- Witness to the directionality of the parabolic Euclidean angle-bisection relation: for
`A = (0, 1)`, `AB = (1, 0)`, and `CD = (1, 1)`, `CD` is focally perpendicular to `AB` and bisects
the Euclidean angle between `AB` and `(0, 1)`, whereas `AB` does not bisect the angle between `CD`
and `(0, 1)`. -/
theorem errata_lemma5_22p_counterexample :
    let A : ℝ × ℝ := (0, 1)
    IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) A (A.1 + 1, A.2 + 0) (1, 1) ∧
      (1 * 1 + 1 * 0) / Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 ∧
      (1 * 1 + 0 * 1) / Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) ≠ (0 : ℝ) := by
  intro A
  have hextr : IsLocalExtrPerp (lengthFromFocusSq 0 1 1 1) A (A.1 + 1, A.2 + 0) (1, 1) := by
    rw [(isPerpendicular_parabolic_focus (A := A) (by norm_num [A])
      (by norm_num : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0)) 1 1).2.1]
    norm_num
  have hne : (1 * 1 + 0 * 1) / Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) ≠ (0 : ℝ) := by
    refine div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact ⟨hextr, by norm_num, hne⟩

/-- Hyperbolic same-signature specialization (`σ = 1, σ_c = 1`, repairing `σ_c = -1`; Lemma 5.8(h),
`parabolic1.tex:3382`): both `IsPerpendicular` and `IsLocalExtrPerp` for
`ephDistSq 1 1` hold iff `u' * u - v' * v = 0`, which for nonzero `(u, v)` and `(u', v')`
characterizes Euclidean bisection by lines parallel to `u = ±v`. -/
theorem isPerpendicular_hyperbolic_same_sig (A : ℝ × ℝ) (u v u' v' : ℝ) :
    (IsPerpendicular (ephDistSq 1 1) A (A.1 + u, A.2 + v) (u', v') ↔ u' * u - v' * v = 0) ∧
    (IsLocalExtrPerp (ephDistSq 1 1) A (A.1 + u, A.2 + v) (u', v') ↔ u' * u - v' * v = 0) ∧
    ((u, v) ≠ (0, 0) → (u', v') ≠ (0, 0) →
      let r₁ := Real.sqrt (u ^ 2 + v ^ 2)
      let r₂ := Real.sqrt (u' ^ 2 + v' ^ 2)
      (u' * u - v' * v = 0 ↔
        ((u' / r₂, v' / r₂) = (v / r₁, u / r₁) ∨
          (u' / r₂, v' / r₂) = (-(v / r₁), -(u / r₁)))) ∧
      (u' * u - v' * v = 0 →
        (u / r₁ + u' / r₂ = v / r₁ + v' / r₂ ∧ u / r₁ - u' / r₂ = -(v / r₁ - v' / r₂)) ∨
        (u / r₁ + u' / r₂ = -(v / r₁ + v' / r₂) ∧ u / r₁ - u' / r₂ = v / r₁ - v' / r₂))) := by
  have hextr := isLocalExtrPerp_ephDistSq_of_mul_eq_one (σ := 1) (σ_c := 1) (one_mul 1)
    A (A.1 + u, A.2 + v) (u', v')
  have heq : ((A.1 - (A.1 + u)) * u' - (1 : ℝ) * (A.2 - (A.2 + v)) * v' = 0) ↔
      u' * u - v' * v = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  have hextr' : IsLocalExtrPerp (ephDistSq 1 1) A (A.1 + u, A.2 + v) (u', v') ↔
      u' * u - v' * v = 0 := hextr.trans heq
  have hfn : (fun t : ℝ => ephDistSq 1 1 A (A.1 + u + t * u', A.2 + v + t * v')) =
      fun t => (u ^ 2 - v ^ 2) + (2 * (u' * u - v' * v)) * t + (u' ^ 2 - v' ^ 2) * t ^ 2 := by
    funext t; rw [ephDistSq_of_mul_eq_one (by norm_num)]; dsimp only; ring
  have hd : HasDerivAt (fun t : ℝ => ephDistSq 1 1 A (A.1 + u + t * u', A.2 + v + t * v'))
      (2 * (u' * u - v' * v)) 0 := by rw [hfn]; exact hasDerivAt_quad_zero _ _ _
  have hp_iff : IsPerpendicular (ephDistSq 1 1) A (A.1 + u, A.2 + v) (u', v') ↔
      u' * u - v' * v = 0 := by
    rw [isPerpendicular_def]; dsimp only; constructor
    · intro h0; have h := h0.unique hd; linarith
    · intro h0; convert hd using 1; linarith
  refine ⟨hp_iff, hextr', fun huv huv' => ?_⟩
  intro r₁ r₂
  have hpos1 : 0 < u ^ 2 + v ^ 2 := by
    by_contra hle; push Not at hle
    exact huv (Prod.ext (by nlinarith [sq_nonneg u, sq_nonneg v])
      (by nlinarith [sq_nonneg u, sq_nonneg v]))
  have hpos2 : 0 < u' ^ 2 + v' ^ 2 := by
    by_contra hle; push Not at hle
    exact huv' (Prod.ext (by nlinarith [sq_nonneg u', sq_nonneg v'])
      (by nlinarith [sq_nonneg u', sq_nonneg v']))
  have hr1 : r₁ ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hr2 : r₂ ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  have hsq1 : r₁ ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hpos1.le
  have hsq2 : r₂ ^ 2 = u' ^ 2 + v' ^ 2 := Real.sq_sqrt hpos2.le
  have hunit_iff : u' * u - v' * v = 0 ↔
      ((u' / r₂, v' / r₂) = (v / r₁, u / r₁) ∨ (u' / r₂, v' / r₂) = (-(v / r₁), -(u / r₁))) := by
    constructor
    · intro h0
      have hsq : (u' * v + v' * u) ^ 2 = (r₁ * r₂) ^ 2 := by
        linear_combination -(u' * u - v' * v) * h0 - (u ^ 2 + v ^ 2) * hsq2 - r₂ ^ 2 * hsq1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
      · left; ext
        · dsimp only; rw [div_eq_div_iff hr2 hr1]
          apply mul_right_cancel₀ hr1
          linear_combination u * h0 + v * hplus + u' * hsq1
        · dsimp only; rw [div_eq_div_iff hr2 hr1]
          apply mul_right_cancel₀ hr1
          linear_combination -v * h0 + u * hplus + v' * hsq1
      · right; ext
        · dsimp only; rw [← neg_div, div_eq_div_iff hr2 hr1]
          apply mul_right_cancel₀ hr1
          linear_combination u * h0 + v * hminus + u' * hsq1
        · dsimp only; rw [← neg_div, div_eq_div_iff hr2 hr1]
          apply mul_right_cancel₀ hr1
          linear_combination -v * h0 + u * hminus + v' * hsq1
    · rintro (hpos | hneg)
      · obtain ⟨hu', hv'⟩ := Prod.mk.inj hpos
        have h1 : u' * r₁ = v * r₂ := (div_eq_div_iff hr2 hr1).mp hu'
        have h2 : v' * r₁ = u * r₂ := (div_eq_div_iff hr2 hr1).mp hv'
        apply mul_right_cancel₀ hr1; linear_combination u * h1 - v * h2
      · obtain ⟨hu', hv'⟩ := Prod.mk.inj hneg
        rw [← neg_div] at hu' hv'
        have h1 : u' * r₁ = -v * r₂ := (div_eq_div_iff hr2 hr1).mp hu'
        have h2 : v' * r₁ = -u * r₂ := (div_eq_div_iff hr2 hr1).mp hv'
        apply mul_right_cancel₀ hr1; linear_combination u * h1 - v * h2
  refine ⟨hunit_iff, fun h0 => ?_⟩
  rcases hunit_iff.mp h0 with hpos | hneg
  · obtain ⟨hu', hv'⟩ := Prod.mk.inj hpos
    exact Or.inl ⟨by rw [hu', hv']; ring, by rw [hu', hv']; ring⟩
  · obtain ⟨hu', hv'⟩ := Prod.mk.inj hneg
    exact Or.inr ⟨by rw [hu', hv']; ring, by rw [hu', hv']; ring⟩

/-- Counterexample showing `u' * u - v' * v = 0` (`(2, 1)` and `(1, 2)`) fails both
`IsPerpendicular` and `IsLocalExtrPerp` for `ephDistSq 1 (-1)` at `(0, 1), (2, 2)` and
`(0, 0), (2, 1)`. -/
theorem errata_lemma5_22h_counterexample :
    let u : ℝ := 2; let v : ℝ := 1; let u' : ℝ := 1; let v' : ℝ := 2
    u' * u - v' * v = 0 ∧
      ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 1) (2, 2) (u', v') ∧
      ¬ IsLocalExtrPerp (ephDistSq 1 (-1)) (0, 1) (2, 2) (u', v') ∧
      ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 0) (2, 1) (u', v') ∧
      ¬ IsLocalExtrPerp (ephDistSq 1 (-1)) (0, 0) (2, 1) (u', v') := by
  intro u v u' v'
  have hD_up : ((0 : ℝ) - 2) ^ 2 * (-1) - (1 - 2) ^ 2 ≠ 0 := by norm_num
  have hD_0 : ((0 : ℝ) - 2) ^ 2 * (-1) - (0 - 1) ^ 2 ≠ 0 := by norm_num
  have hn_up : ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 1) (2, 2) (u', v') := by
    rw [(isPerpendicular_ephDistSq_iff 1 (-1) hD_up (u', v')).1, ephPencilFactor_def,
      ephPerpVec_fst, ephPerpVec_snd]; dsimp only [u', v']; norm_num
  have hn_0 : ¬ IsPerpendicular (ephDistSq 1 (-1)) (0, 0) (2, 1) (u', v') := by
    rw [(isPerpendicular_ephDistSq_iff 1 (-1) hD_0 (u', v')).1, ephPencilFactor_def,
      ephPerpVec_fst, ephPerpVec_snd]; dsimp only [u', v']; norm_num
  exact ⟨by norm_num [u, v, u', v'], hn_up,
    fun h => hn_up (h.isPerpendicular (hasDerivAt_ephDistSq_line 1 (-1) hD_up _).differentiableAt),
    hn_0,
    fun h => hn_0 (h.isPerpendicular (hasDerivAt_ephDistSq_line 1 (-1) hD_0 _).differentiableAt)⟩

end PerpendicularityAndOrthogonality
end Papers.arxiv_math_0512416
