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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_math_0512416.FocalOrthogonality

/-!
# Metric Properties from Cycle Invariants and Conformality of Distances and Lengths

This module formalizes §5.1 and the distance/length `SL(2, ℝ)`-conformality theorems of §5.2
(up to Proposition 5.1) of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of
Invariants* (`arXiv:math/0512416`) in Lean under standard Lean axioms:

1. **Distances and lengths from cycle invariants (§5.1)**: squared `σ_c`-radius `cycleRadiusSq`,
   squared `σ_c`-diameter `cycleDiameterSq`, variational distance `ephDistSq` and parabolic
   distance `parabolicDistSq` derived via `pencilThroughTwo`, and directed lengths from centre
   (`lengthFromCenterSq`) and focus (`focalParam`, `focalParamParabolic`, `lengthFromFocusSq`).
2. **Conformal properties of Möbius maps (§5.2, Proposition 5.1)**: Jacobian
   `moebiusDerivVec` and quadratic covariance, together with sharp `SL(2, ℝ)`-conformality
   characterizations (`IsConformalSqAt`, `IsSL2ConformalSq`) for `ephDistSq`, `parabolicDistSq`,
   `lengthFromCenterSq`, and (in the real-domain regime `σ * σ_r ≠ 1`) `lengthFromFocusSq` (see
   `ArcLengthPerpendicularity` for `IsSL2RealFocalConformal` and the complex-valued `σ * σ_r = 1`
   extension `isSL2ComplexFocalConformal_of_mul_eq_one`).

## Main declarations

- `Papers.arxiv_math_0512416.cycleRadiusSq`, `Papers.arxiv_math_0512416.cycleDiameterSq`,
  `Papers.arxiv_math_0512416.ephDistSq`, `Papers.arxiv_math_0512416.parabolicDistSq`,
  `Papers.arxiv_math_0512416.variational_ephDistSq`,
  `Papers.arxiv_math_0512416.lengthFromCenterSq`, `Papers.arxiv_math_0512416.focalRad`,
  `Papers.arxiv_math_0512416.lengthFromFocusSq`.
- `Papers.arxiv_math_0512416.moebiusDerivVec`, `Papers.arxiv_math_0512416.IsConformalSqAt`,
  `Papers.arxiv_math_0512416.IsSL2ConformalSq`,
  `Papers.arxiv_math_0512416.isSL2ConformalSq_ephDistSq_iff`,
  `Papers.arxiv_math_0512416.isSL2ConformalSq_parabolicDistSq_iff`,
  `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromCenterSq_iff`,
  `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_neg_one`,
  `Papers.arxiv_math_0512416.isSL2ConformalSq_lengthFromFocusSq_iff` (`σ * σ_r ≠ 1`).

## Source correspondence

- `parabolic1.tex`, §5.1 and §5.2.

## Formalization notes

See `README.md#formalization-notes` for documented discrepancies and Lean counterexamples:
`errata_cor5_1_counterexample`, `errata_lemma5_10_proof_m_counterexample`,
`errata_rem5_11_3_counterexample`, and `errata_prop5_13_2_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Distances and Lengths from Cycle Invariants (§5.1) -/

section DistancesAndLengths

/-- Squared `σ_c`-radius `det(C^s_{σ_c}) / k²` (Definition 5.1, Eq. (5.1)). -/
def cycleRadiusSq {K : Type*} [Field K] (σ_c s : K) (c : CycleCoeffs K) : K :=
  cycleDet σ_c s c / c.k ^ 2

theorem cycleRadiusSq_def {K : Type*} [Field K] (σ_c s : K) (c : CycleCoeffs K) :
    cycleRadiusSq σ_c s c = cycleDet σ_c s c / c.k ^ 2 := by rfl

/-- Explicit formula `(l² - σ_c n² - m k) / k²` for `cycleRadiusSq` (Definition 5.1, Eq. (5.1)). -/
theorem cycleRadiusSq_eq {K : Type*} [Field K] (σ_c : K) {s : K} (hs : s ^ 2 = 1)
    (c : CycleCoeffs K) :
    cycleRadiusSq σ_c s c = (c.l ^ 2 - σ_c * c.n ^ 2 - c.m * c.k) / c.k ^ 2 := by
  rw [cycleRadiusSq_def, cycleDet_def, hs, mul_one]

@[simp]
theorem cycleRadiusSq_smul {K : Type*} [Field K] (σ_c s : K) {r : K} (hr : r ≠ 0)
    (c : CycleCoeffs K) : cycleRadiusSq σ_c s (r • c) = cycleRadiusSq σ_c s c := by
  rw [cycleRadiusSq_def, cycleRadiusSq_def, cycleDet_smul, CycleCoeffs.smul_k, smul_eq_mul,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

/-- The squared `σ_c`-radius equals the `σ_c`-determinant of the `k`-normalized cycle. -/
theorem cycleDet_kNormalize_eq_cycleRadiusSq {K : Type*} [Field K] (σ_c s : K)
    (c : CycleCoeffs K) : cycleDet σ_c s (kNormalize c) = cycleRadiusSq σ_c s c := by
  change cycleDet σ_c s (c.k⁻¹ • c) = cycleDet σ_c s c / c.k ^ 2
  rw [cycleDet_smul, inv_pow, div_eq_inv_mul]

/-- Squared `σ_c`-diameter `4 r²` of a cycle `c`. -/
def cycleDiameterSq {K : Type*} [Field K] (σ_c s : K) (c : CycleCoeffs K) : K :=
  4 * cycleRadiusSq σ_c s c

theorem cycleDiameterSq_def {K : Type*} [Field K] (σ_c s : K) (c : CycleCoeffs K) :
    cycleDiameterSq σ_c s c = 4 * cycleRadiusSq σ_c s c := by rfl

@[simp]
theorem cycleDiameterSq_smul {K : Type*} [Field K] (σ_c s : K) {r : K} (hr : r ≠ 0)
    (c : CycleCoeffs K) : cycleDiameterSq σ_c s (r • c) = cycleDiameterSq σ_c s c := by
  rw [cycleDiameterSq_def, cycleDiameterSq_def, cycleRadiusSq_smul σ_c s hr]

/-- For `det`-normalized cycles (`det = 1`, Lemma 5.1), squared `σ_c`-radius is `1 / k²`. -/
theorem cycleRadiusSq_of_isDetNormalized {K : Type*} [Field K] {σ_c s : K} {c : CycleCoeffs K}
    (h : IsDetNormalized σ_c s c) : cycleRadiusSq σ_c s c = 1 / c.k ^ 2 := by
  change cycleDet σ_c s c = 1 at h; rw [cycleRadiusSq_def, h]

/-- Elliptic and hyperbolic geometric meaning of `cycleRadiusSq` (Definition 5.1,
Eq. (5.1)). -/
theorem cycleQuadric_eph_radiusSq (c : CycleCoeffs ℝ) (hk : c.k ≠ 0) {s : ℝ} (hs : s ^ 2 = 1)
    (p : ℝ × ℝ) :
    (cycleQuadric (-1 : ℝ) c p = 0 ↔
      (p.1 - c.l / c.k) ^ 2 + (p.2 - c.n / c.k) ^ 2 = cycleRadiusSq (-1 : ℝ) s c) ∧
    (cycleQuadric (1 : ℝ) c p = 0 ↔
      (p.1 - c.l / c.k) ^ 2 - (p.2 + c.n / c.k) ^ 2 = cycleRadiusSq (1 : ℝ) s c) :=
  ⟨by rw [cycleQuadric_elliptic_circle c hk p, cycleRadiusSq_eq (-1 : ℝ) hs c]
      exact Eq.to_iff (congrArg _ (by ring)),
   by rw [cycleQuadric_hyperbolic_hyperbola c hk p, cycleRadiusSq_eq (1 : ℝ) hs c]
      exact Eq.to_iff (congrArg _ (by ring))⟩

/-- Parabolic diameter via real roots `(u₁ - u₂)² = cycleDiameterSq 0 s c`. -/
theorem cycleDiameterSq_parabolic_roots (s : ℝ) (c : CycleCoeffs ℝ) (hk : c.k ≠ 0)
    (hdisc : 0 ≤ c.l ^ 2 - c.k * c.m) :
    let u₁ := (c.l + Real.sqrt (c.l ^ 2 - c.k * c.m)) / c.k
    let u₂ := (c.l - Real.sqrt (c.l ^ 2 - c.k * c.m)) / c.k
    c.k * u₁ ^ 2 - 2 * c.l * u₁ + c.m = 0 ∧
      c.k * u₂ ^ 2 - 2 * c.l * u₂ + c.m = 0 ∧ (u₁ - u₂) ^ 2 = cycleDiameterSq 0 s c := by
  intro u₁ u₂
  have hsq : Real.sqrt (c.l ^ 2 - c.k * c.m) ^ 2 = c.l ^ 2 - c.k * c.m := Real.sq_sqrt hdisc
  refine ⟨by simp only [u₁]; field_simp [hk]; linear_combination hsq,
    by simp only [u₂]; field_simp [hk]; linear_combination hsq, ?_⟩
  rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def]
  simp only [u₁, u₂]; field_simp [hk]; linear_combination 4 * hsq

/-- Parabolic diameter via adjoint roots `-(u₃ - u₄)² = cycleDiameterSq 0 s c`. -/
theorem cycleDiameterSq_parabolic_adjoint_roots (s : ℝ) (c : CycleCoeffs ℝ) (hk : c.k ≠ 0)
    (hdisc : c.l ^ 2 - c.k * c.m ≤ 0) :
    let u₃ := (c.l + Real.sqrt (c.k * c.m - c.l ^ 2)) / c.k
    let u₄ := (c.l - Real.sqrt (c.k * c.m - c.l ^ 2)) / c.k
    (-c.k * u₃ ^ 2 + 2 * c.l * u₃ + c.m - 2 * c.l ^ 2 / c.k = 0) ∧
      (-c.k * u₄ ^ 2 + 2 * c.l * u₄ + c.m - 2 * c.l ^ 2 / c.k = 0) ∧
      (-(u₃ - u₄) ^ 2 = cycleDiameterSq 0 s c) := by
  intro u₃ u₄
  have hsq : Real.sqrt (c.k * c.m - c.l ^ 2) ^ 2 = c.k * c.m - c.l ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨by simp only [u₃]; field_simp [hk]; linear_combination -hsq,
    by simp only [u₄]; field_simp [hk]; linear_combination -hsq, ?_⟩
  rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def]
  simp only [u₃, u₄]; field_simp [hk]; linear_combination -4 * hsq

/-- Relation `r²_{σ_c} = -4 f u_{σ_c}` whenever `k ≠ 0`, `n ≠ 0`, and `s² = 1`. -/
theorem cycleRadiusSq_eq_neg_four_focalLength_mul_focus_snd {K : Type*} [Field K] [NeZero (2 : K)]
    (σ_c : K) {s : K} (hs : s ^ 2 = 1) (c : CycleCoeffs K) (hk : c.k ≠ 0) (hn : c.n ≠ 0) :
    cycleRadiusSq σ_c s c = -4 * focalLength c * (cycleFocus σ_c c).2 := by
  rw [cycleRadiusSq_eq σ_c hs c, focalLength_def, cycleFocus_snd]
  field_simp [NeZero.ne (2 : K), hk, hn]; ring

@[simp] theorem cycleRadiusSq_zeroRadiusCycle {K : Type*} [Field K] (σ : K) {s : K}
    (hs : s ^ 2 = 1) (p : K × K) : cycleRadiusSq σ s (zeroRadiusCycle σ p) = 0 := by
  rw [cycleRadiusSq_def, cycleDet_zeroRadiusCycle σ hs p, zero_div]

@[simp] theorem cycleDiameterSq_zeroRadiusCycle {K : Type*} [Field K] (σ : K) {s : K}
    (hs : s ^ 2 = 1) (p : K × K) : cycleDiameterSq σ s (zeroRadiusCycle σ p) = 0 := by
  rw [cycleDiameterSq_def, cycleRadiusSq_zeroRadiusCycle σ hs p, mul_zero]

/-- Squared variational `(σ, σ_c)`-distance (Definition 5.2, Eq. (5.2)). -/
noncomputable def ephDistSq (σ σ_c : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  ((σ_c * ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) + 4 * (1 - σ * σ_c) * y.2 * y'.2) /
      ((y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2)) *
    ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2)

theorem ephDistSq_def (σ σ_c : ℝ) (y y' : ℝ × ℝ) :
    ephDistSq σ σ_c y y' =
      ((σ_c * ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) + 4 * (1 - σ * σ_c) * y.2 * y'.2) /
          ((y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2)) *
        ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) := by rfl

/-- Squared parabolic distance `(u - u')²` (Definition 5.2, Eq. (5.3)). -/
def parabolicDistSq (y y' : ℝ × ℝ) : ℝ := (y.1 - y'.1) ^ 2

@[simp] theorem parabolicDistSq_def (y y' : ℝ × ℝ) : parabolicDistSq y y' = (y.1 - y'.1) ^ 2 := by
  rfl

theorem ephDistSq_symm (σ σ_c : ℝ) (y y' : ℝ × ℝ) :
    ephDistSq σ σ_c y y' = ephDistSq σ σ_c y' y := by
  rw [ephDistSq_def, ephDistSq_def]; congr 1 <;> [congr 1 <;> ring; ring]

theorem parabolicDistSq_symm (y y' : ℝ × ℝ) : parabolicDistSq y y' = parabolicDistSq y' y := by
  rw [parabolicDistSq_def, parabolicDistSq_def]; ring

/-- Same-signature reduction (`σ * σ_c = 1`): `ephDistSq σ σ_c y y' = (u - u')² - σ (v - v')²`. -/
theorem ephDistSq_of_mul_eq_one {σ σ_c : ℝ} (hσσ : σ * σ_c = 1) (y y' : ℝ × ℝ) :
    ephDistSq σ σ_c y y' = (y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2 := by
  rw [ephDistSq_def]; set X : ℝ := (y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2
  by_cases hX : X = 0
  · rw [hX, mul_zero]
  · have hσc : σ_c ≠ 0 := fun h0 => by simp [h0] at hσσ
    have hnum : σ_c * X + 4 * (1 - σ * σ_c) * y.2 * y'.2 = σ_c * X := by
      rw [hσσ, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
    have hden : (y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2 = σ_c * X := by
      simp only [X]; linear_combination (y.2 - y'.2) ^ 2 * hσσ
    rw [hnum, hden, div_self (mul_ne_zero hσc hX), one_mul]

/-- Clifford square expression `-( (u - u') e₀ + (v - v') e₁ )² = (u - u')² - σ (v - v')²`. -/
theorem clifford_sq_dist_eq (σ : ℝ) (y y' : ℝ × ℝ) :
    -(planeVec ℝ σ (y.1 - y'.1, y.2 - y'.2)) ^ 2 =
      algebraMap ℝ (EPHClifford ℝ σ) ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) := by
  rw [sq, planeVec_mul_self, ← map_neg]; congr 1; ring

/-- Non-infinitesimal jump of `ephDistSq (-1) 1` near `(u, v)` (`v ≠ 0`). -/
theorem ephDistSq_non_zero_limit_mixed (u v : ℝ) (hv : v ≠ 0) :
    Filter.Tendsto (fun t : ℝ => ephDistSq (-1) 1 (u, v) (u, v + t))
        (nhdsWithin 0 {0}ᶜ) (nhds (-8 * v ^ 2)) ∧
      Filter.Tendsto (fun t : ℝ => ephDistSq (-1) 1 (u, v) (u + t, v))
        (nhdsWithin 0 {0}ᶜ) (nhds (8 * v ^ 2)) ∧ -8 * v ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)⟩
  · refine (by
        convert ((by fun_prop : Continuous fun t : ℝ => -(t ^ 2 + 8 * v * (v + t))).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds using 2; ring :
      Filter.Tendsto (fun t : ℝ => -(t ^ 2 + 8 * v * (v + t))) (nhdsWithin 0 {0}ᶜ)
        (nhds (-8 * v ^ 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ephDistSq_def]; dsimp only
    field_simp [pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht)]; ring
  · refine (by
        convert ((by fun_prop : Continuous fun t : ℝ => t ^ 2 + 8 * v ^ 2).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds using 2; ring :
      Filter.Tendsto (fun t : ℝ => t ^ 2 + 8 * v ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (8 * v ^ 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ephDistSq_def]; dsimp only
    field_simp [pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht)]; ring

/-- Naive `σ = 0` substitution into `ephDistSq` fails (Remark 5.3(2), `parabolic1.tex:3037`). -/
theorem ephDistSq_zero_sub_parabolicDistSq (σ_c : ℝ) (y y' : ℝ × ℝ)
    (hden : (y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2 ≠ 0) :
    ephDistSq 0 σ_c y y' - parabolicDistSq y y' =
      ((y.2 + y'.2) ^ 2 / ((y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2)) * (y.1 - y'.1) ^ 2 := by
  rw [ephDistSq_def, parabolicDistSq_def]
  set D : ℝ := (y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2
  have hD : D ≠ 0 := hden; field_simp [hD]; simp only [D]; ring

/-- The 1-parameter pencil of `k = 1` `σ`-cycles passing through `y` and `y'` when `v ≠ v'`. -/
noncomputable def pencilThroughTwo (σ : ℝ) (y y' : ℝ × ℝ) (l : ℝ) : CycleCoeffs ℝ :=
  let n := ((y.1 ^ 2 - σ * y.2 ^ 2) - (y'.1 ^ 2 - σ * y'.2 ^ 2) - 2 * l * (y.1 - y'.1)) /
      (2 * (y.2 - y'.2))
  ⟨1, l, n, 2 * l * y.1 + 2 * n * y.2 - (y.1 ^ 2 - σ * y.2 ^ 2)⟩

theorem pencilThroughTwo_def (σ : ℝ) (y y' : ℝ × ℝ) (l : ℝ) :
    pencilThroughTwo σ y y' l =
      let n := ((y.1 ^ 2 - σ * y.2 ^ 2) - (y'.1 ^ 2 - σ * y'.2 ^ 2) - 2 * l * (y.1 - y'.1)) /
          (2 * (y.2 - y'.2))
      ⟨1, l, n, 2 * l * y.1 + 2 * n * y.2 - (y.1 ^ 2 - σ * y.2 ^ 2)⟩ := by rfl

@[simp] theorem pencilThroughTwo_k (σ : ℝ) (y y' : ℝ × ℝ) (l : ℝ) :
    (pencilThroughTwo σ y y' l).k = 1 := by rfl

@[simp] theorem pencilThroughTwo_l (σ : ℝ) (y y' : ℝ × ℝ) (l : ℝ) :
    (pencilThroughTwo σ y y' l).l = l := by rfl

/-- Exact incidence and uniqueness of `pencilThroughTwo` when `y.2 ≠ y'.2`. -/
theorem pencilThroughTwo_characterization (σ : ℝ) (y y' : ℝ × ℝ) (hv : y.2 ≠ y'.2) :
    (∀ l : ℝ, cycleQuadric σ (pencilThroughTwo σ y y' l) y = 0 ∧
        cycleQuadric σ (pencilThroughTwo σ y y' l) y' = 0) ∧
    (∀ c : CycleCoeffs ℝ, c.k = 1 → cycleQuadric σ c y = 0 → cycleQuadric σ c y' = 0 →
        c = pencilThroughTwo σ y y' c.l) := by
  have hsub : y.2 - y'.2 ≠ 0 := sub_ne_zero.mpr hv
  refine ⟨fun l => ⟨by simp [cycleQuadric_def, pencilThroughTwo_def]; ring, ?_⟩,
    fun c hk hy hy' => ?_⟩
  · simp only [cycleQuadric_def, pencilThroughTwo_def]; field_simp [hsub]; ring
  · rw [cycleQuadric_def, hk] at hy hy'
    have hn : c.n = ((y.1 ^ 2 - σ * y.2 ^ 2) - (y'.1 ^ 2 - σ * y'.2 ^ 2) -
        2 * c.l * (y.1 - y'.1)) / (2 * (y.2 - y'.2)) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hsub)]; linarith
    ext <;> simp only [pencilThroughTwo_def, hk, hn]
    rw [hn] at hy; linarith

/-- Critical pencil parameter `l₀` for `cycleDiameterSq σ_c 1 (pencilThroughTwo σ y y' l)`. -/
noncomputable def criticalPencilParam (σ σ_c : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  ((y'.1 + y.1) + (σ_c * σ - 1) * (y'.1 - y.1) * (y.2 ^ 2 - y'.2 ^ 2) /
      ((y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2)) / 2

theorem criticalPencilParam_def (σ σ_c : ℝ) (y y' : ℝ × ℝ) :
    criticalPencilParam σ σ_c y y' =
      ((y'.1 + y.1) + (σ_c * σ - 1) * (y'.1 - y.1) * (y.2 ^ 2 - y'.2 ^ 2) /
          ((y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2)) / 2 := by rfl

theorem criticalPencilParam_of_mul_eq_one {σ σ_c : ℝ} (hσσ : σ * σ_c = 1) (y y' : ℝ × ℝ) :
    criticalPencilParam σ σ_c y y' = (y.1 + y'.1) / 2 := by
  rw [criticalPencilParam_def, mul_comm σ_c σ, hσσ, sub_self]; ring

/-- Quadratic completion-of-the-square identity for the `σ_c`-diameter along `pencilThroughTwo`. -/
theorem cycleDiameterSq_pencilThroughTwo_eq (σ σ_c : ℝ) (y y' : ℝ × ℝ) (hv : y.2 ≠ y'.2)
    (hden : (y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2 ≠ 0) (l : ℝ) :
    cycleDiameterSq σ_c 1 (pencilThroughTwo σ y y' l) =
      ephDistSq σ σ_c y y' -
        (4 * ((y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2) / (y.2 - y'.2) ^ 2) *
          (l - criticalPencilParam σ σ_c y y') ^ 2 := by
  have hsub : y.2 - y'.2 ≠ 0 := sub_ne_zero.mpr hv
  set D := (y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2
  set B := (σ_c * σ - 1) * (y'.1 - y.1) * (y.2 ^ 2 - y'.2 ^ 2)
  set n_l := ((y.1 ^ 2 - σ * y.2 ^ 2) - (y'.1 ^ 2 - σ * y'.2 ^ 2) - 2 * l * (y.1 - y'.1)) /
      (2 * (y.2 - y'.2))
  set l₀ := criticalPencilParam σ σ_c y y'
  have hn_eq : 2 * (y.2 - y'.2) * n_l =
      (y.1 ^ 2 - σ * y.2 ^ 2) - (y'.1 ^ 2 - σ * y'.2 ^ 2) - 2 * l * (y.1 - y'.1) :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hsub)
  have hl₀_eq : 2 * D * l₀ = (y'.1 + y.1) * D + B := by
    simp only [l₀, criticalPencilParam_def]; linear_combination mul_div_cancel₀ B hden
  rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def, pencilThroughTwo_def, ephDistSq_def]
  dsimp only
  rw [show (y.1 - y'.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2 = D by simp only [D]; ring]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hsub) hden)
  have h1 : (y.2 - y'.2) ^ 2 * D *
      (4 * ((l ^ 2 - σ_c * 1 ^ 2 * n_l ^ 2 -
        (2 * l * y.1 + 2 * n_l * y.2 - (y.1 ^ 2 - σ * y.2 ^ 2)) * 1) / 1 ^ 2)) =
      D * (4 * (y.2 - y'.2) ^ 2 * (l ^ 2 - 2 * l * y.1 + (y.1 ^ 2 - σ * y.2 ^ 2)) -
        σ_c * (2 * (y.2 - y'.2) * n_l) ^ 2 -
        4 * (y.2 - y'.2) * y.2 * (2 * (y.2 - y'.2) * n_l)) := by ring
  have h2 : (y.2 - y'.2) ^ 2 * D *
      (((σ_c * ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) + 4 * (1 - σ * σ_c) * y.2 * y'.2) / D) *
        ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) - (4 * D / (y.2 - y'.2) ^ 2) * (l - l₀) ^ 2) =
      (y.2 - y'.2) ^ 2 * ((σ_c * ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) +
          4 * (1 - σ * σ_c) * y.2 * y'.2) * (D / D)) * ((y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) -
        ((y.2 - y'.2) ^ 2 / (y.2 - y'.2) ^ 2) *
          (4 * D ^ 2 * l ^ 2 - 4 * D * l * (2 * D * l₀) + (2 * D * l₀) ^ 2) := by ring
  rw [div_self hden, div_self (pow_ne_zero 2 hsub), mul_one, one_mul, hl₀_eq] at h2
  rw [hn_eq] at h1; rw [h1, h2]; dsimp only [D, B]; ring

/-- Variational derivation of `ephDistSq` (Lemma 5.2, Eq. (5.2), Eq. (5.4)). -/
theorem variational_ephDistSq (σ σ_c : ℝ) (y y' : ℝ × ℝ) (hv : y.2 ≠ y'.2)
    (hden : (y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2 ≠ 0) :
    let l₀ := criticalPencilParam σ σ_c y y'
    let f := fun l : ℝ => cycleDiameterSq σ_c 1 (pencilThroughTwo σ y y' l)
    (∀ l : ℝ, deriv f l = 0 ↔ l = l₀) ∧ IsLocalExtr f l₀ ∧ f l₀ = ephDistSq σ σ_c y y' := by
  intro l₀ f
  set C : ℝ := 4 * ((y'.1 - y.1) ^ 2 * σ_c - (y.2 - y'.2) ^ 2) / (y.2 - y'.2) ^ 2
  have hC : C ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hden) (pow_ne_zero 2 (sub_ne_zero.mpr hv))
  have hf_eq : ∀ l : ℝ, f l = ephDistSq σ σ_c y y' - C * (l - l₀) ^ 2 :=
    cycleDiameterSq_pencilThroughTwo_eq σ σ_c y y' hv hden
  refine ⟨fun l => ?_, ?_, by simp [hf_eq]⟩
  · have hd : HasDerivAt f (-2 * C * (l - l₀)) l := by
      rw [show f = fun x => ephDistSq σ σ_c y y' - C * (x - l₀) ^ 2 from funext hf_eq]
      have h1 : HasDerivAt (fun x : ℝ => x - l₀) 1 l := (hasDerivAt_id l).sub_const l₀
      convert (hasDerivAt_const l (ephDistSq σ σ_c y y')).sub ((h1.pow 2).const_mul C) using 1
      ring
    rw [hd.deriv, mul_eq_zero]
    exact ⟨fun h => sub_eq_zero.mp (h.resolve_left (mul_ne_zero (by norm_num) hC)),
      fun hl => Or.inr (sub_eq_zero.mpr hl)⟩
  · rcases lt_or_gt_of_ne hC with hCneg | hCpos
    · exact Or.inl (Filter.Eventually.of_forall fun l => by
        rw [hf_eq l, hf_eq l₀]; nlinarith [sq_nonneg (l - l₀)])
    · exact Or.inr (Filter.Eventually.of_forall fun l => by
        rw [hf_eq l, hf_eq l₀]; nlinarith [sq_nonneg (l - l₀)])

/-- Horizontal-case (`y.2 = y'.2`, `y.1 ≠ y'.1`, `σ_c ≠ 0`) variational derivation of
`ephDistSq`. -/
theorem variational_ephDistSq_horizontal (σ σ_c u u' v : ℝ) (hu : u ≠ u') (hσc : σ_c ≠ 0) :
    let pencilH : ℝ → CycleCoeffs ℝ :=
      fun n => ⟨1, (u + u') / 2, n, u * u' + 2 * n * v + σ * v ^ 2⟩
    (∀ c : CycleCoeffs ℝ,
      c.k = 1 → cycleQuadric σ c (u, v) = 0 → cycleQuadric σ c (u', v) = 0 →
        c = pencilH c.n) ∧
    (∀ n : ℝ,
      deriv (fun x => cycleDiameterSq σ_c 1 (pencilH x)) n = 0 ↔ n = -v / σ_c) ∧
    cycleDiameterSq σ_c 1 (pencilH (-v / σ_c)) = ephDistSq σ σ_c (u, v) (u', v) := by
  intro pencilH; have hsub : u - u' ≠ 0 := sub_ne_zero.mpr hu
  have hf_eq : ∀ n : ℝ, cycleDiameterSq σ_c 1 (pencilH n) =
      ephDistSq σ σ_c (u, v) (u', v) - 4 * σ_c * (n - (-v / σ_c)) ^ 2 := fun n => by
    rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def, ephDistSq_def]; simp only [pencilH]
    rw [show (u - u') ^ 2 * σ_c - (v - v) ^ 2 = (u - u') ^ 2 * σ_c by ring]
    field_simp [hsub, hσc]; ring
  refine ⟨fun c hk h1 h2 => ?_, fun n => ?_, by simp [hf_eq]⟩
  · rw [cycleQuadric_def, hk] at h1 h2
    have hl : c.l = (u + u') / 2 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hsub) (by linarith)
    ext <;> simp only [pencilH, hk, hl]; rw [hl] at h1; linarith
  · have hd : HasDerivAt (fun x => cycleDiameterSq σ_c 1 (pencilH x))
        (-8 * σ_c * (n - (-v / σ_c))) n := by
      rw [show (fun x => cycleDiameterSq σ_c 1 (pencilH x)) =
          fun x => ephDistSq σ σ_c (u, v) (u', v) - 4 * σ_c * (x - (-v / σ_c)) ^ 2 from
        funext hf_eq]
      have h1 : HasDerivAt (fun x : ℝ => x - (-v / σ_c)) 1 n :=
        (hasDerivAt_id n).sub_const (-v / σ_c)
      convert (hasDerivAt_const n (ephDistSq σ σ_c (u, v) (u', v))).sub
        ((h1.pow 2).const_mul (4 * σ_c)) using 1; ring
    rw [hd.deriv, mul_eq_zero]
    exact ⟨fun h => sub_eq_zero.mp (h.resolve_left (mul_ne_zero (by norm_num) hσc)),
      fun hn => Or.inr (sub_eq_zero.mpr hn)⟩

/-- Parabolic boundary variational theorem (Lemma 5.2, Eq. (5.3)). -/
theorem variational_parabolicDistSq (y y' : ℝ × ℝ) (hv : y.2 ≠ y'.2) :
    let l_p := (y.1 + y'.1) / 2
    (∀ l : ℝ,
      (pencilThroughTwo 0 y y' l).n =
        (y.1 - y'.1) * (y.1 + y'.1 - 2 * l) / (2 * (y.2 - y'.2))) ∧
    (y.1 ≠ y'.1 → ∀ l : ℝ, (pencilThroughTwo 0 y y' l).n = 0 ↔ l = l_p) ∧
    (∀ σ_c : ℝ, cycleDiameterSq σ_c 1 (pencilThroughTwo 0 y y' l_p) = parabolicDistSq y y') ∧
    (∀ l : ℝ,
      cycleDiameterSq 0 1 (pencilThroughTwo 0 y y' l) =
        parabolicDistSq y y' + 4 * (l - l_p) ^ 2 -
          4 * (pencilThroughTwo 0 y y' l).n * (y.2 + y'.2)) := by
  intro l_p; have h2sub : 2 * (y.2 - y'.2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hv)
  refine ⟨fun l => by simp [pencilThroughTwo_def]; congr 1; ring, fun hu l => ?_,
    fun σ_c => ?_, fun l => ?_⟩
  · simp only [pencilThroughTwo_def, l_p, div_eq_zero_iff, h2sub, or_false]
    rw [show (y.1 ^ 2 - 0 * y.2 ^ 2) - (y'.1 ^ 2 - 0 * y'.2 ^ 2) - 2 * l * (y.1 - y'.1) =
        (y.1 - y'.1) * (y.1 + y'.1 - 2 * l) by ring, mul_eq_zero]
    simp only [sub_ne_zero.mpr hu, false_or]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def, pencilThroughTwo_def,
      parabolicDistSq_def]; simp only [l_p]; field_simp [h2sub]; ring
  · rw [cycleDiameterSq_def, cycleRadiusSq_def, cycleDet_def, pencilThroughTwo_def,
      parabolicDistSq_def]; dsimp only; simp only [l_p]; field_simp [h2sub]; ring

/-- For `k = 1` cycles and `s² = 1` (Corollary 5.1, `parabolic1.tex:3010`), the scalar part `Re`
of the inner product equals the `σ_c`-squared centre separation minus both squared `σ_c`-radii
(see `errata_cor5_1_counterexample` for the nonzero `e₀₁` bivector part of `cycleInner` and the
`s² = 1` requirement). -/
theorem cycleInnerRe_eq_center_dist_sub_radii {K : Type*} [Field K] (σ_c : K) {s : K}
    (hs : s ^ 2 = 1) {c c' : CycleCoeffs K} (hc : c.k = 1) (hc' : c'.k = 1) :
    cycleInnerRe σ_c s c c' =
      ((c.l - c'.l) ^ 2 - σ_c * (c.n - c'.n) ^ 2) -
        cycleRadiusSq σ_c s c - cycleRadiusSq σ_c s c' := by
  rw [cycleInnerRe_eq, cycleRadiusSq_eq σ_c hs c, cycleRadiusSq_eq σ_c hs c', hc, hc', hs]
  simp only [one_pow, div_one, mul_one]; ring

/-- Counterexample witness for Corollary 5.1 (`parabolic1.tex:3010`): `cycleInner` has a nonzero
`e₀₁` bivector coefficient `2`, and `cycleInnerRe` fails the identity when `s² ≠ 1` (`s = 0`). -/
theorem errata_cor5_1_counterexample :
    let c₁ : CycleCoeffs ℝ := ⟨1, 1, 0, 0⟩
    let c₂ : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    let c₃ : CycleCoeffs ℝ := ⟨1, 0, 0, 0⟩
    cliffE01 (cycleInner (-1 : ℝ) 1 c₁ c₂) = 2 ∧
      cycleInner (-1 : ℝ) 1 c₁ c₂ ≠ algebraMap ℝ (EPHClifford ℝ (-1))
        (((c₁.l - c₂.l) ^ 2 - (-1 : ℝ) * (c₁.n - c₂.n) ^ 2) -
          cycleRadiusSq (-1) 1 c₁ - cycleRadiusSq (-1) 1 c₂) ∧
      cycleInnerRe (1 : ℝ) 0 c₂ c₃ ≠ ((c₂.l - c₃.l) ^ 2 - (1 : ℝ) * (c₂.n - c₃.n) ^ 2) -
        cycleRadiusSq 1 0 c₂ - cycleRadiusSq 1 0 c₃ := by
  intro c₁ c₂ c₃
  refine ⟨by rw [cycleInner_eq]; simp [c₁, c₂], fun heq => ?_,
    by simp [c₂, c₃, cycleInnerRe_eq, cycleRadiusSq_def, cycleDet_def]⟩
  have h01 := congrArg cliffE01 heq; rw [cycleInner_eq] at h01; simp [c₁, c₂] at h01

/-- Squared `σ_c`-length `l²_{c_{σ_c}}(y, y')` from `σ_r`-centre `y` (Definition 5.3). -/
def lengthFromCenterSq (σ σ_r σ_c : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  (y.1 - y'.1) ^ 2 - σ * y'.2 ^ 2 + 2 * σ_r * y.2 * y'.2 - σ_c * y.2 ^ 2

theorem lengthFromCenterSq_def (σ σ_r σ_c : ℝ) (y y' : ℝ × ℝ) :
    lengthFromCenterSq σ σ_r σ_c y y' =
      (y.1 - y'.1) ^ 2 - σ * y'.2 ^ 2 + 2 * σ_r * y.2 * y'.2 - σ_c * y.2 ^ 2 := by rfl

/-- The unique `k = 1` `σ`-cycle with `σ_r`-centre at `y` (`σ_r ≠ 0`) passing through `y'`. -/
noncomputable def cycleFromCenter (σ σ_r : ℝ) (y y' : ℝ × ℝ) : CycleCoeffs ℝ :=
  ⟨1, y.1, -y.2 / σ_r, 2 * y.1 * y'.1 - 2 * (y.2 / σ_r) * y'.2 - (y'.1 ^ 2 - σ * y'.2 ^ 2)⟩

theorem cycleFromCenter_def (σ σ_r : ℝ) (y y' : ℝ × ℝ) :
    cycleFromCenter σ σ_r y y' =
      ⟨1, y.1, -y.2 / σ_r,
       2 * y.1 * y'.1 - 2 * (y.2 / σ_r) * y'.2 - (y'.1 ^ 2 - σ * y'.2 ^ 2)⟩ := by rfl

/-- Lemma 5.3(1) (Eq. (5.5), Definition 5.3): `cycleFromCenter σ σ_r y y'` is the unique
`k = 1` `σ`-cycle with `σ_r`-centre `y` through `y'`, and its `σ_c`-radius squared equals
`lengthFromCenterSq σ σ_r σ_c y y'`. -/
theorem cycleFromCenter_characterization (σ σ_r σ_c : ℝ) (hσr : σ_r ^ 2 = 1) (y y' : ℝ × ℝ) :
    let c := cycleFromCenter σ σ_r y y'
    cycleCenter σ_r c = y ∧ cycleQuadric σ c y' = 0 ∧
      (∀ d : CycleCoeffs ℝ, d.k = 1 → cycleCenter σ_r d = y → cycleQuadric σ d y' = 0 → d = c) ∧
      cycleRadiusSq σ_c 1 c = lengthFromCenterSq σ σ_r σ_c y y' := by
  intro c; have hne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  refine ⟨?_, by simp only [c, cycleFromCenter_def, cycleQuadric_def]; ring,
    fun d hdk hdc hdq => ?_, ?_⟩
  · ext <;> [simp [c, cycleFromCenter_def, cycleCenter_def];
      (simp only [c, cycleFromCenter_def, cycleCenter_def, div_one]; field_simp [hne])]
  · have hl : d.l = y.1 := by simpa [cycleCenter_def, hdk] using congrArg Prod.fst hdc
    have hn : d.n = -y.2 / σ_r := by
      have h2 := congrArg Prod.snd hdc
      simp only [cycleCenter_def, hdk, div_one] at h2; rw [eq_div_iff hne]; linarith
    rw [cycleQuadric_def, hdk, hl, hn, neg_div] at hdq
    ext <;> simp only [c, cycleFromCenter_def, hdk, hl, hn]; linarith
  · rw [cycleRadiusSq_eq σ_c (one_pow 2) c, lengthFromCenterSq_def]
    simp only [c, cycleFromCenter_def, one_pow, div_one, mul_one]; field_simp [hne]
    linear_combination -(2 * σ_r * y.2 * y'.2 - σ_c * y.2 ^ 2) * hσr

/-- Non-symmetry witness, same-signature reduction, and parabolic centre-lengths. -/
theorem lengthFromCenterSq_properties (y y' : ℝ × ℝ) :
    lengthFromCenterSq 0 1 1 (0, 1) (0, 2) ≠ lengthFromCenterSq 0 1 1 (0, 2) (0, 1) ∧
      (∀ σ : ℝ, lengthFromCenterSq σ σ σ y y' = (y.1 - y'.1) ^ 2 - σ * (y.2 - y'.2) ^ 2) ∧
      (∀ σ_c : ℝ,
        lengthFromCenterSq 0 1 σ_c y y' = (y.1 - y'.1) ^ 2 + 2 * y.2 * y'.2 - σ_c * y.2 ^ 2) :=
  ⟨by norm_num [lengthFromCenterSq_def],
   fun σ => by rw [lengthFromCenterSq_def]; ring,
   fun σ_c => by rw [lengthFromCenterSq_def]; ring⟩

/-- Focal radicand `σ_r (u' - u)² + (v' - v)² - σ σ_r v'²` (Eq. (5.7), `parabolic1.tex:3067`):
a real focal cycle exists iff `0 ≤ focalRad σ σ_r y y'`. -/
def focalRad (σ σ_r : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2

@[simp] theorem focalRad_def (σ σ_r : ℝ) (y y' : ℝ × ℝ) :
    focalRad σ σ_r y y' = σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2 := by rfl

/-- Elliptic/hyperbolic focal parameter `p` (`σ_r ≠ 0`, `sign ∈ {-1, 1}`, Eq. (5.7)). -/
noncomputable def focalParam (σ σ_r sign : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  σ_r * (-(y'.2 - y.2) +
    sign * Real.sqrt (σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2))

theorem focalParam_def (σ σ_r sign : ℝ) (y y' : ℝ × ℝ) :
    focalParam σ σ_r sign y y' = σ_r * (-(y'.2 - y.2) +
      sign * Real.sqrt (σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2)) := by rfl

/-- Parabolic focal parameter `((u' - u)² - σ v'²) / (2(v' - v))` (Eq. (5.8)). -/
noncomputable def focalParamParabolic (σ : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) / (2 * (y'.2 - y.2))

theorem focalParamParabolic_def (σ : ℝ) (y y' : ℝ × ℝ) :
    focalParamParabolic σ y y' = ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) / (2 * (y'.2 - y.2)) := by rfl

/-- Quadratic polynomial `(σ_r - σ_c) p² - 2 v p` (Eq. (5.6)). -/
def lengthFromFocusFormula (σ_r σ_c v p : ℝ) : ℝ := (σ_r - σ_c) * p ^ 2 - 2 * v * p

@[simp] theorem lengthFromFocusFormula_def (σ_r σ_c v p : ℝ) :
    lengthFromFocusFormula σ_r σ_c v p = (σ_r - σ_c) * p ^ 2 - 2 * v * p := by rfl

/-- Squared `σ_c`-length `l²_{f_{σ_c}}(y, y')` from `σ_r`-focus `y` (Definition 5.3). -/
noncomputable def lengthFromFocusSq (σ σ_r σ_c sign : ℝ) (y y' : ℝ × ℝ) : ℝ :=
  let p := if σ_r = 0 then focalParamParabolic σ y y' else focalParam σ σ_r sign y y'
  lengthFromFocusFormula σ_r σ_c y.2 p

theorem lengthFromFocusSq_def (σ σ_r σ_c sign : ℝ) (y y' : ℝ × ℝ) :
    lengthFromFocusSq σ σ_r σ_c sign y y' = lengthFromFocusFormula σ_r σ_c y.2
      (if σ_r = 0 then focalParamParabolic σ y y' else focalParam σ σ_r sign y y') := by rfl

@[simp] theorem lengthFromFocusSq_zero (σ σ_c sign : ℝ) (y y' : ℝ × ℝ) :
    lengthFromFocusSq σ 0 σ_c sign y y' =
      lengthFromFocusFormula 0 σ_c y.2 (focalParamParabolic σ y y') := by
  simp [lengthFromFocusSq_def]

theorem lengthFromFocusSq_of_ne_zero (σ : ℝ) {σ_r : ℝ} (hσr : σ_r ≠ 0) (σ_c sign : ℝ)
    (y y' : ℝ × ℝ) : lengthFromFocusSq σ σ_r σ_c sign y y' =
      lengthFromFocusFormula σ_r σ_c y.2 (focalParam σ σ_r sign y y') := by
  simp [lengthFromFocusSq_def, hσr]

/-- `k = 1` `σ`-cycle `⟨1, u, p, 2 p v' - u'² + 2 u u' + σ v'²⟩` through `y'` with `n = p`. -/
def cycleFromFocus (σ : ℝ) (y y' : ℝ × ℝ) (p : ℝ) : CycleCoeffs ℝ :=
  ⟨1, y.1, p, 2 * p * y'.2 - y'.1 ^ 2 + 2 * y.1 * y'.1 + σ * y'.2 ^ 2⟩

theorem cycleFromFocus_def (σ : ℝ) (y y' : ℝ × ℝ) (p : ℝ) :
    cycleFromFocus σ y y' p =
      ⟨1, y.1, p, 2 * p * y'.2 - y'.1 ^ 2 + 2 * y.1 * y'.1 + σ * y'.2 ^ 2⟩ := by rfl

/-- Focus-incidence and radius characterization (Lemma 5.3(2), Lemma 5.3(2), Eq. (5.6)). -/
theorem cycleFromFocus_characterization (σ σ_r σ_c : ℝ) (y y' : ℝ × ℝ) {p : ℝ} (hp : p ≠ 0) :
    let c := cycleFromFocus σ y y' p
    cycleQuadric σ c y' = 0 ∧
      (cycleFocus σ_r c = y ↔
        σ_r * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0) ∧
      (cycleFocus σ_r c = y → cycleRadiusSq σ_c 1 c = lengthFromFocusFormula σ_r σ_c y.2 p) := by
  intro c
  have hfocus_iff : cycleFocus σ_r c = y ↔
      σ_r * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0 := by
    rw [Prod.ext_iff]; simp only [c, cycleFromFocus_def, cycleFocus_def, div_one, true_and, mul_one]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hp)]; constructor <;> intro h <;> linarith
  refine ⟨by simp only [c, cycleFromFocus_def, cycleQuadric_def]; ring, hfocus_iff, fun hf => ?_⟩
  have hroot := hfocus_iff.mp hf
  rw [cycleRadiusSq_eq σ_c (one_pow 2) c, lengthFromFocusFormula_def]
  simp only [c, cycleFromFocus_def, one_pow, div_one, mul_one]; linarith

/-- Root verification for `focalParam` and `focalParamParabolic` (Lemma 5.3(2), Eq. (5.7), Eq.
(5.8)). -/
theorem focalParam_satisfies_quadratic (σ σ_r σ_c sign : ℝ) (y y' : ℝ × ℝ) :
    (σ_r ^ 2 = 1 → sign ^ 2 = 1 →
      0 ≤ σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2 →
      let p := focalParam σ σ_r sign y y'
      σ_r * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0 ∧
        (p ≠ 0 → cycleFocus σ_r (cycleFromFocus σ y y' p) = y ∧
          cycleRadiusSq σ_c 1 (cycleFromFocus σ y y' p) =
            lengthFromFocusSq σ σ_r σ_c sign y y')) ∧
    (y'.2 ≠ y.2 →
      let p := focalParamParabolic σ y y'
      0 * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0 ∧
        (p ≠ 0 → cycleFocus 0 (cycleFromFocus σ y y' p) = y ∧
          cycleRadiusSq σ_c 1 (cycleFromFocus σ y y' p) =
            lengthFromFocusSq σ 0 σ_c sign y y')) := by
  refine ⟨fun hσr hsign hrad => ?_, fun hv => ?_⟩
  · intro p; have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
    set R := Real.sqrt (σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2)
    have hquad : σ_r * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0 := by
      change σ_r * (σ_r * (-(y'.2 - y.2) + sign * R)) ^ 2 +
          2 * (y'.2 - y.2) * (σ_r * (-(y'.2 - y.2) + sign * R)) -
          ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0
      linear_combination σ_r * (-(y'.2 - y.2) + sign * R) ^ 2 * hσr + σ_r * R ^ 2 * hsign +
        σ_r * Real.sq_sqrt hrad + ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) * hσr
    refine ⟨hquad, fun hp => ?_⟩
    have hchar := cycleFromFocus_characterization σ σ_r σ_c y y' hp
    have hf := hchar.2.1.mpr hquad
    rw [lengthFromFocusSq_of_ne_zero σ hσr_ne σ_c sign y y']; exact ⟨hf, hchar.2.2 hf⟩
  · intro p
    have hquad : 0 * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) = 0 := by
      simp only [p, focalParamParabolic_def]
      field_simp [mul_ne_zero two_ne_zero (sub_ne_zero.mpr hv)]; ring
    refine ⟨hquad, fun hp => ?_⟩
    have hchar := cycleFromFocus_characterization σ 0 σ_c y y' hp
    have hf := hchar.2.1.mpr hquad; rw [lengthFromFocusSq_zero]; exact ⟨hf, hchar.2.2 hf⟩

/-- Counterexample witness for the extraneous `σ_r` factor in `m`. -/
theorem errata_lemma5_10_proof_m_counterexample :
    let y : ℝ × ℝ := (0, 1); let y' : ℝ × ℝ := (2, 3); let p : ℝ := 5
    let c_printed : CycleCoeffs ℝ :=
      ⟨1, y.1, p, 2 * (-1 : ℝ) * p * y'.2 - y'.1 ^ 2 + 2 * y.1 * y'.1 + 1 * y'.2 ^ 2⟩
    0 < y.2 ∧ 0 < y'.2 ∧ focalParam 1 (-1) (-1) y y' = p ∧
      cycleQuadric 1 (cycleFromFocus 1 y y' p) y' = 0 ∧
      cycleFocus (-1) (cycleFromFocus 1 y y' p) = y ∧ cycleQuadric 1 c_printed y' ≠ 0 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num [cycleFromFocus_def, cycleQuadric_def],
    by ext <;> norm_num [cycleFromFocus_def, cycleFocus_def], by norm_num [cycleQuadric_def]⟩
  rw [focalParam_def, show (-1 : ℝ) * (2 - 0) ^ 2 + (3 - 1) ^ 2 - 1 * (-1) * 3 ^ 2 = (3 : ℝ) ^ 2
    by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Parabolic distance via `focalParam 0 1 sign`: `p² + 2 (v' - v) p` (Remark 5.4(2)). -/
theorem parabolicDistSq_eq_focalParam {sign : ℝ} (hsign : sign ^ 2 = 1) (y y' : ℝ × ℝ) :
    let p := focalParam 0 1 sign y y'
    parabolicDistSq y y' = p ^ 2 + 2 * (y'.2 - y.2) * p := by
  intro p
  have hrad : 0 ≤ (1 : ℝ) * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - 0 * 1 * y'.2 ^ 2 := by
    nlinarith [sq_nonneg (y'.1 - y.1), sq_nonneg (y'.2 - y.2)]
  have hquad := ((focalParam_satisfies_quadratic 0 1 0 sign y y').1 (one_pow 2) hsign hrad).1
  change (1 : ℝ) * p ^ 2 + 2 * (y'.2 - y.2) * p - ((y'.1 - y.1) ^ 2 - 0 * y'.2 ^ 2) = 0 at hquad
  rw [parabolicDistSq_def]; linear_combination -hquad

/-- Counterexample witness for the sign-reversed `(v - v')` parabolic distance identity. -/
theorem errata_rem5_11_3_counterexample :
    let y : ℝ × ℝ := (0, 1); let y' : ℝ × ℝ := (2, 2)
    0 < y.2 ∧ 0 < y'.2 ∧ ∀ sign : ℝ, sign ^ 2 = 1 →
      let p := focalParam 0 1 sign y y'
      parabolicDistSq y y' ≠ p ^ 2 + 2 * (y.2 - y'.2) * p := by
  intro y y'; refine ⟨by norm_num, by norm_num, fun sign hsign hbad => ?_⟩
  let p := focalParam 0 1 sign y y'
  have hp_eq := parabolicDistSq_eq_focalParam hsign y y'; dsimp only at hp_eq
  have hzero : p = 0 := by linarith
  simp only [p, focalParam_def, y, y', show (1 : ℝ) * (2 - 0) ^ 2 + (2 - 1) ^ 2 - 0 * 1 * 2 ^ 2 =
    5 by norm_num] at hzero
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rcases sq_eq_one_iff.mp hsign with rfl | rfl <;> nlinarith [hsqrt5]

end DistancesAndLengths

/-! ### 2. Conformal Properties of Möbius Maps & Invariant Arc-Length (§5.2) -/

section ConformalityAndArcLength

/-- Jacobian linear action of `moebiusAct σ g` at `y = (u, v)` on tangent vector `w = (du, dv)`. -/
noncomputable def moebiusDerivVec (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) : ℝ × ℝ :=
  let P := g.1 1 0 * y.1 + g.1 1 1; let Q := g.1 1 0 * y.2; let D := P ^ 2 - σ * Q ^ 2
  (((P ^ 2 + σ * Q ^ 2) * w.1 - 2 * σ * P * Q * w.2) / D ^ 2,
   (-2 * P * Q * w.1 + (P ^ 2 + σ * Q ^ 2) * w.2) / D ^ 2)

theorem moebiusDerivVec_def (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y w : ℝ × ℝ) :
    moebiusDerivVec σ g y w =
      let P := g.1 1 0 * y.1 + g.1 1 1; let Q := g.1 1 0 * y.2; let D := P ^ 2 - σ * Q ^ 2
      (((P ^ 2 + σ * Q ^ 2) * w.1 - 2 * σ * P * Q * w.2) / D ^ 2,
       (-2 * P * Q * w.1 + (P ^ 2 + σ * Q ^ 2) * w.2) / D ^ 2) := by rfl

@[simp] theorem moebiusDerivVec_fst (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) : (moebiusDerivVec σ g y w).1 =
      (((g.1 1 0 * y.1 + g.1 1 1) ^ 2 + σ * (g.1 1 0 * y.2) ^ 2) * w.1 -
        2 * σ * (g.1 1 0 * y.1 + g.1 1 1) * (g.1 1 0 * y.2) * w.2) /
        ((g.1 1 0 * y.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * y.2) ^ 2) ^ 2 := by rfl

@[simp] theorem moebiusDerivVec_snd (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) : (moebiusDerivVec σ g y w).2 =
      (-2 * (g.1 1 0 * y.1 + g.1 1 1) * (g.1 1 0 * y.2) * w.1 +
        ((g.1 1 0 * y.1 + g.1 1 1) ^ 2 + σ * (g.1 1 0 * y.2) ^ 2) * w.2) /
        ((g.1 1 0 * y.1 + g.1 1 1) ^ 2 - σ * (g.1 1 0 * y.2) ^ 2) ^ 2 := by rfl

/-- Fundamental conformal quadratic-form covariance of `moebiusDerivVec`: for every `σ ∈ ℝ`,
`du'² - σ dv'² = (du² - σ dv²) / cliffNormSq (moebiusDenom σ g y) ^ 2`. -/
theorem moebiusDerivVec_quadForm (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    (moebiusDerivVec σ g y w).1 ^ 2 - σ * (moebiusDerivVec σ g y w).2 ^ 2 =
      (w.1 ^ 2 - σ * w.2 ^ 2) / cliffNormSq (moebiusDenom σ g y) ^ 2 := by
  rw [cliffNormSq_moebiusDenom] at hden ⊢; rw [moebiusDerivVec_fst, moebiusDerivVec_snd]
  set P := g.1 1 0 * y.1 + g.1 1 1; set Q := g.1 1 0 * y.2
  rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div,
    show ((P ^ 2 + σ * Q ^ 2) * w.1 - 2 * σ * P * Q * w.2) ^ 2 -
        σ * (-2 * P * Q * w.1 + (P ^ 2 + σ * Q ^ 2) * w.2) ^ 2 =
        (P ^ 2 - σ * Q ^ 2) ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) by ring,
    sq ((P ^ 2 - σ * Q ^ 2) ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hden)]

/-- Chain rule for `moebiusAct σ g` along any differentiable curve `γ : ℝ → ℝ × ℝ`. -/
theorem hasDerivAt_moebiusAct_comp (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t₀ : ℝ}
    (hγ1 : HasDerivAt (fun t => (γ t).1) w.1 t₀)
    (hγ2 : HasDerivAt (fun t => (γ t).2) w.2 t₀)
    (hden : cliffNormSq (moebiusDenom σ g (γ t₀)) ≠ 0) :
    HasDerivAt (fun t => (moebiusAct σ g (γ t)).1) (moebiusDerivVec σ g (γ t₀) w).1 t₀ ∧
      HasDerivAt (fun t => (moebiusAct σ g (γ t)).2) (moebiusDerivVec σ g (γ t₀) w).2 t₀ := by
  set a := g.1 0 0; set b := g.1 0 1; set c := g.1 1 0; set d := g.1 1 1
  have hdet : a * d - b * c = 1 := (Matrix.det_fin_two g.1).symm.trans g.prop
  set u₀ := (γ t₀).1; set v₀ := (γ t₀).2; set P := c * u₀ + d; set Q := c * v₀
  set D := P ^ 2 - σ * Q ^ 2
  have hD : D ≠ 0 := by rwa [cliffNormSq_moebiusDenom] at hden
  set Den : ℝ → ℝ := fun t => (c * (γ t).1 + d) ^ 2 - σ * (c * (γ t).2) ^ 2
  set N₁ : ℝ → ℝ := fun t => (a * (γ t).1 + b) * (c * (γ t).1 + d) - σ * a * c * (γ t).2 ^ 2
  have hDen : HasDerivAt Den (2 * P * (c * w.1) - σ * (2 * Q * (c * w.2))) t₀ := by
    convert (((hγ1.const_mul c).add_const d).pow 2).sub
      (((hγ2.const_mul c).pow 2).const_mul σ) using 1; simp only [P, Q]; ring
  have hN₁ : HasDerivAt N₁ ((a * w.1 * P + (a * u₀ + b) * (c * w.1)) -
      σ * a * c * (2 * v₀ * w.2)) t₀ := by
    convert (((hγ1.const_mul a).add_const b).mul ((hγ1.const_mul c).add_const d)).sub
      ((hγ2.pow 2).const_mul (σ * a * c)) using 1; simp only [P, u₀, v₀]; ring
  refine ⟨?_, ?_⟩
  · rw [show (fun t => (moebiusAct σ g (γ t)).1) = fun t => N₁ t / Den t from
      funext fun t => moebiusAct_fst σ g (γ t)]
    convert hN₁.div hDen hD using 1; change _ / D ^ 2 = _ / D ^ 2; congr 1
    simp only [N₁, P, Q, u₀, v₀]
    linear_combination -(((c * (γ t₀).1 + d) ^ 2 + σ * (c * (γ t₀).2) ^ 2) * w.1 -
      2 * σ * (c * (γ t₀).1 + d) * (c * (γ t₀).2) * w.2) * hdet
  · rw [show (fun t => (moebiusAct σ g (γ t)).2) = fun t => (γ t).2 / Den t from
      funext fun t => moebiusAct_snd σ g (γ t)]
    convert hγ2.div hDen hD using 1; change _ / D ^ 2 = _ / D ^ 2; congr 1
    simp only [P, Q, v₀]; ring

/-- Directional derivative of `moebiusAct σ g` along `t ↦ y + t • w` at `t = 0`. -/
theorem hasDerivAt_moebiusAct_line (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    HasDerivAt (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1)
        (moebiusDerivVec σ g y w).1 0 ∧
      HasDerivAt (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2)
        (moebiusDerivVec σ g y w).2 0 := by
  have hy0 : (y.1 + (0 : ℝ) * w.1, y.2 + (0 : ℝ) * w.2) = y := by ext <;> simp
  have hcomp := hasDerivAt_moebiusAct_comp σ g (γ := fun t => (y.1 + t * w.1, y.2 + t * w.2))
    (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add y.1)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add y.2) (by rwa [hy0])
  rwa [hy0] at hcomp

private lemma tendsto_moebiusAct_at (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    Filter.Tendsto (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1)
        (nhdsWithin 0 {0}ᶜ) (nhds (moebiusAct σ g y).1) ∧
      Filter.Tendsto (fun t : ℝ => (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2)
        (nhdsWithin 0 {0}ᶜ) (nhds (moebiusAct σ g y).2) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_moebiusAct_line σ g y w hden
  have hy0 : (y.1 + (0 : ℝ) * w.1, y.2 + (0 : ℝ) * w.2) = y := by ext <;> simp
  exact ⟨by simpa [hy0] using hd1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    by simpa [hy0] using hd2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma tendsto_moebiusAct_slopes (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y w : ℝ × ℝ) (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    Filter.Tendsto (fun t : ℝ => ((moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1 -
        (moebiusAct σ g y).1) / t) (nhdsWithin 0 {0}ᶜ) (nhds (moebiusDerivVec σ g y w).1) ∧
      Filter.Tendsto (fun t : ℝ => ((moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2 -
        (moebiusAct σ g y).2) / t) (nhdsWithin 0 {0}ᶜ) (nhds (moebiusDerivVec σ g y w).2) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_moebiusAct_line σ g y w hden
  have hy0 : (y.1 + (0 : ℝ) * w.1, y.2 + (0 : ℝ) * w.2) = y := by ext <;> simp
  have helper : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' 0 →
      Filter.Tendsto (fun t : ℝ => (f t - f 0) / t) (nhdsWithin 0 {0}ᶜ) (nhds f') := fun h => by
    convert hasDerivAt_iff_tendsto_slope_zero.mp h using 1; funext t; simp [div_eq_inv_mul]
  exact ⟨by have h := helper hd1; rwa [hy0] at h, by have h := helper hd2; rwa [hy0] at h⟩

private lemma tendsto_linear_ray (y w : ℝ × ℝ) :
    Filter.Tendsto (fun t : ℝ => ((y.1 + t * w.1) - y.1) / t) (nhdsWithin 0 {0}ᶜ) (nhds w.1) ∧
      Filter.Tendsto (fun t : ℝ => ((y.2 + t * w.2) - y.2) / t) (nhdsWithin 0 {0}ᶜ) (nhds w.2) ∧
      Filter.Tendsto (fun t : ℝ => y.1 + t * w.1) (nhdsWithin 0 {0}ᶜ) (nhds y.1) ∧
      Filter.Tendsto (fun t : ℝ => y.2 + t * w.2) (nhdsWithin 0 {0}ᶜ) (nhds y.2) :=
  let hslope (a b : ℝ) : Filter.Tendsto (fun t : ℝ => ((a + t * b) - a) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds b) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    field_simp [Set.mem_compl_singleton_iff.mp ht]; ring)
  let hcont (a b : ℝ) : Filter.Tendsto (fun t : ℝ => a + t * b) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => a + t * b).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  ⟨hslope y.1 w.1, hslope y.2 w.2, hcont y.1 w.1, hcont y.2 w.2⟩

/-- Pointwise conformality (Definition 5.4, Eq. (5.9)). -/
def IsConformalSqAt (σ : ℝ) (dSq : ℝ × ℝ → ℝ × ℝ → ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ) : Prop :=
  (∃ w : ℝ × ℝ, ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dSq y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℝ × ℝ,
      (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dSq y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) →
      Filter.Tendsto (fun t : ℝ =>
        dSq (moebiusAct σ g y) (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) /
          dSq y (y.1 + t * w.1, y.2 + t * w.2)) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds κ)

theorem isConformalSqAt_def (σ : ℝ) (dSq : ℝ × ℝ → ℝ × ℝ → ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ) :
    IsConformalSqAt σ dSq g y ↔
      (∃ w : ℝ × ℝ, ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dSq y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) ∧
        ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℝ × ℝ,
          (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dSq y (y.1 + t * w.1, y.2 + t * w.2) ≠ 0) →
          Filter.Tendsto (fun t : ℝ =>
            dSq (moebiusAct σ g y) (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)) /
              dSq y (y.1 + t * w.1, y.2 + t * w.2)) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds κ)
    := by exact Iff.rfl

/-- `SL(2, ℝ)`-conformality of `dSq` on `{y | 0 < y.2}` (Definition 5.4). -/
def IsSL2ConformalSq (σ : ℝ) (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ),
    0 < y.2 → 0 < cliffNormSq (moebiusDenom σ g y) → IsConformalSqAt σ dSq g y

theorem isSL2ConformalSq_def (σ : ℝ) (dSq : ℝ × ℝ → ℝ × ℝ → ℝ) :
    IsSL2ConformalSq σ dSq ↔ ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ),
      0 < y.2 → 0 < cliffNormSq (moebiusDenom σ g y) → IsConformalSqAt σ dSq g y := by exact Iff.rfl

private lemma isConformalSqAt_quadForm (σ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (y : ℝ × ℝ) (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    IsConformalSqAt σ (fun p q => (p.1 - q.1) ^ 2 - σ * (p.2 - q.2) ^ 2) g y := by
  set D := cliffNormSq (moebiusDenom σ g y)
  have hw10 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (y.1 - (y.1 + t * 1)) ^ 2 - σ * (y.2 - (y.2 + t * 0)) ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht)
  refine ⟨⟨(1, 0), hw10⟩, 1 / D ^ 2, div_pos one_pos (sq_pos_of_ne_zero hden), fun w hw => ?_⟩
  have hw_ne : w.1 ^ 2 - σ * w.2 ^ 2 ≠ 0 := fun h0 => by
    obtain ⟨t, ht⟩ := hw.exists; exact ht (by linear_combination t ^ 2 * h0)
  obtain ⟨hs1, hs2⟩ := tendsto_moebiusAct_slopes σ g y w hden
  have hnum : Filter.Tendsto (fun t : ℝ =>
      (((moebiusAct σ g y).1 - (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).1) ^ 2 -
        σ * ((moebiusAct σ g y).2 -
          (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)).2) ^ 2) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((w.1 ^ 2 - σ * w.2 ^ 2) / D ^ 2)) := by
    have hcomb := (hs1.pow 2).sub ((hs2.pow 2).const_mul σ)
    rw [moebiusDerivVec_quadForm σ g y w hden] at hcomb
    refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    field_simp [Set.mem_compl_singleton_iff.mp ht]; ring
  have hdiv := hnum.div (tendsto_const_nhds (x := w.1 ^ 2 - σ * w.2 ^ 2)) hw_ne
  rw [show (w.1 ^ 2 - σ * w.2 ^ 2) / D ^ 2 / (w.1 ^ 2 - σ * w.2 ^ 2) = 1 / D ^ 2 by
    field_simp [hw_ne]] at hdiv
  refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Pi.div_apply]
  rw [show (y.1 - (y.1 + t * w.1)) ^ 2 - σ * (y.2 - (y.2 + t * w.2)) ^ 2 =
      t ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) by ring, div_div, mul_comm (t ^ 2)]

/-- Same-signature conformality of `ephDistSq`
(Definition 5.4, Eq. (5.9)). -/
theorem isConformalSqAt_ephDistSq_of_mul_eq_one {σ σ_c : ℝ} (hσσ : σ * σ_c = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (y : ℝ × ℝ)
    (hden : cliffNormSq (moebiusDenom σ g y) ≠ 0) :
    IsConformalSqAt σ (ephDistSq σ σ_c) g y := by
  rw [show ephDistSq σ σ_c = fun p q => (p.1 - q.1) ^ 2 - σ * (p.2 - q.2) ^ 2 from
    funext fun p => funext fun q => ephDistSq_of_mul_eq_one hσσ p q]
  exact isConformalSqAt_quadForm σ g y hden

private lemma tendsto_ephDistSq_curve (σ σ_c : ℝ) (p : ℝ × ℝ) (q : ℝ → ℝ × ℝ) (du dv : ℝ)
    (hq1 : Filter.Tendsto (fun t => ((q t).1 - p.1) / t) (nhdsWithin 0 {0}ᶜ) (nhds du))
    (hq2 : Filter.Tendsto (fun t => ((q t).2 - p.2) / t) (nhdsWithin 0 {0}ᶜ) (nhds dv))
    (hq_snd : Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2))
    (hden : du ^ 2 * σ_c - dv ^ 2 ≠ 0) :
    Filter.Tendsto (fun t => ephDistSq σ σ_c p (q t)) (nhdsWithin 0 {0}ᶜ)
      (nhds (4 * (1 - σ * σ_c) * p.2 ^ 2 * (du ^ 2 - σ * dv ^ 2) / (du ^ 2 * σ_c - dv ^ 2))) := by
  have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul_lim : ∀ {g : ℝ → ℝ} {d : ℝ}, Filter.Tendsto (fun t => g t / t) (nhdsWithin 0 {0}ᶜ)
      (nhds d) → Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds 0) := fun {g d} hg => by
    have hm : Filter.Tendsto (fun t => (g t / t) * t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      convert hg.mul hid using 2; ring
    refine hm.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (Set.mem_compl_singleton_iff.mp ht)
  have hA : Filter.Tendsto (fun t => σ_c * ((p.1 - (q t).1) ^ 2 - σ * (p.2 - (q t).2) ^ 2) +
      4 * (1 - σ * σ_c) * p.2 * (q t).2)
      (nhdsWithin 0 {0}ᶜ) (nhds (4 * (1 - σ * σ_c) * p.2 ^ 2)) := by
    have hA0 := ((((hmul_lim hq1).neg.pow 2).sub (((hmul_lim hq2).neg.pow 2).const_mul σ)).const_mul
      σ_c).add (hq_snd.const_mul (4 * (1 - σ * σ_c) * p.2))
    rw [show σ_c * ((-0) ^ 2 - σ * (-0) ^ 2) + 4 * (1 - σ * σ_c) * p.2 * p.2 =
        4 * (1 - σ * σ_c) * p.2 ^ 2 by ring] at hA0
    exact hA0.congr (fun t => by simp only [neg_sub, sub_sq])
  have hC : Filter.Tendsto
      (fun t => (((q t).1 - p.1) / t) ^ 2 * σ_c - (((q t).2 - p.2) / t) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (du ^ 2 * σ_c - dv ^ 2)) :=
    ((hq1.pow 2).mul_const σ_c).sub (hq2.pow 2)
  refine ((hA.mul ((hq1.pow 2).sub ((hq2.pow 2).const_mul σ))).div hC hden).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hC.eventually_ne hden] with t ht hCt
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  have hCt' : (p.1 - (q t).1) ^ 2 * σ_c - (p.2 - (q t).2) ^ 2 ≠ 0 := fun h0 =>
    hCt (by field_simp [ht0]; linear_combination h0)
  rw [ephDistSq_def]; simp only [Pi.div_apply]; field_simp [ht0, hCt, hCt']; ring

private lemma neg_c_denom_pos (σ : ℝ) :
    let c := 1 / (2 * (1 + |σ|))
    0 < c ∧ (subgroupN' (-c)).1 1 0 = c ∧ (subgroupN' (-c)).1 1 1 = 1 ∧
      0 < cliffNormSq (moebiusDenom σ (subgroupN' (-c)) (0, 1)) := by
  intro c; have hc_pos : 0 < c := by positivity
  refine ⟨hc_pos, by simp, by simp, ?_⟩
  rw [cliffNormSq_moebiusDenom, subgroupN'_entry_10, neg_neg, subgroupN'_entry_11]
  have habs : |σ * c ^ 2| ≤ 1 / 4 := by
    rw [abs_mul, sq, abs_mul, abs_of_pos hc_pos]
    have hden_pos : 0 < 1 + |σ| := by linarith [abs_nonneg σ]
    calc |σ| * (c * c) = |σ| / (4 * (1 + |σ|) ^ 2) := by
          simp only [c]; field_simp [hden_pos.ne']; ring
      _ ≤ (1 + |σ|) ^ 2 / (4 * (1 + |σ|) ^ 2) := by gcongr; nlinarith [abs_nonneg σ]
      _ = 1 / 4 := by field_simp [hden_pos.ne']
  linarith [(abs_le.mp habs).2]

/-- Proposition 5.1(1): sharp `SL(2, ℝ)`-conformality of `ephDistSq`
(`σ ∈ {-1, 1}`, `σ_c ∈ {-1, 0, 1}`). -/
theorem isSL2ConformalSq_ephDistSq_iff {σ σ_c : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (hσc : σ_c = -1 ∨ σ_c = 0 ∨ σ_c = 1) :
    IsSL2ConformalSq σ (ephDistSq σ σ_c) ↔ σ * σ_c = 1 := by
  constructor
  · intro hconf; by_contra hne
    let g := subgroupN' (-1 / 2 : ℝ)
    have h10 : g.1 1 0 = 1 / 2 := by simp [g]; norm_num
    have h11 : g.1 1 1 = 1 := by simp [g]
    have hD_pos : 0 < cliffNormSq (moebiusDenom σ g (0, 1)) := by
      rw [cliffNormSq_moebiusDenom, h10, h11]; rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨_, κ, _, hκ⟩ := hconf g (0, 1) one_pos hD_pos
    let f : ℝ × ℝ → ℝ := fun w => w.1 ^ 2 * σ_c - w.2 ^ 2
    let df : ℝ × ℝ → ℝ := fun w =>
      (moebiusDerivVec σ g (0, 1) w).1 ^ 2 * σ_c - (moebiusDerivVec σ g (0, 1) w).2 ^ 2
    have hratio : ∀ w : ℝ × ℝ, w.1 ^ 2 - σ * w.2 ^ 2 ≠ 0 → f w ≠ 0 → df w ≠ 0 →
        κ = (f w / df w) / cliffNormSq (moebiusDenom σ g (0, 1)) ^ 4 := by
      intro w hq hd1 hd2; obtain ⟨hl1, hl2, _, hls⟩ := tendsto_linear_ray (0, 1) w
      have hden_lim := tendsto_ephDistSq_curve σ σ_c (0, 1)
        (fun t => (0 + t * w.1, 1 + t * w.2)) w.1 w.2 hl1 hl2 hls hd1
      have h1mc : 1 - σ * σ_c ≠ 0 := sub_ne_zero.mpr (fun h => hne h.symm)
      have hl_ne : 4 * (1 - σ * σ_c) * (1 : ℝ) ^ 2 * (w.1 ^ 2 - σ * w.2 ^ 2) / f w ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1mc)
          (by norm_num)) hq) hd1
      obtain ⟨hs1, hs2⟩ := tendsto_moebiusAct_slopes σ g (0, 1) w hD_pos.ne'
      have hnum_lim := tendsto_ephDistSq_curve σ σ_c (moebiusAct σ g (0, 1))
        (fun t => moebiusAct σ g (0 + t * w.1, 1 + t * w.2)) (moebiusDerivVec σ g (0, 1) w).1
        (moebiusDerivVec σ g (0, 1) w).2 hs1 hs2
        (tendsto_moebiusAct_at σ g (0, 1) w hD_pos.ne').2 hd2
      have heq := tendsto_nhds_unique (hκ w (hden_lim.eventually_ne hl_ne))
        (hnum_lim.div hden_lim hl_ne)
      rw [heq, moebiusDerivVec_quadForm σ g (0, 1) w hD_pos.ne', moebiusAct_snd,
        ← cliffNormSq_moebiusDenom]
      set D := cliffNormSq (moebiusDenom σ g (0, 1)); change _ = (f w / df w) / D ^ 4
      dsimp only [f, df]; field_simp [hD_pos.ne', h1mc, hq, hd1, hd2]
    have hfail : ∀ w1 w2 : ℝ × ℝ, w1.1 ^ 2 - σ * w1.2 ^ 2 ≠ 0 → f w1 ≠ 0 → df w1 ≠ 0 →
        w2.1 ^ 2 - σ * w2.2 ^ 2 ≠ 0 → f w2 ≠ 0 → df w2 ≠ 0 →
        f w1 * df w2 ≠ f w2 * df w1 → False := fun w1 w2 a1 b1 c1 a2 b2 c2 hneq => by
      have hmul := congrArg (· * cliffNormSq (moebiusDenom σ g (0, 1)) ^ 4)
        ((hratio w1 a1 b1 c1).symm.trans (hratio w2 a2 b2 c2))
      simp only [div_mul_cancel₀ _ (pow_ne_zero 4 hD_pos.ne')] at hmul
      exact hneq ((div_eq_div_iff c1 c2).mp hmul)
    rcases hσ with rfl | rfl <;> rcases hσc with rfl | rfl | rfl <;> first
      | (apply hne; norm_num; done)
      | exact hfail (0, 1) (2, 1) (by norm_num) (by norm_num)
          (by simp [df, moebiusDerivVec_fst, moebiusDerivVec_snd, h10, h11]; norm_num)
          (by norm_num) (by norm_num)
          (by simp [df, moebiusDerivVec_fst, moebiusDerivVec_snd, h10, h11]; norm_num)
          (by simp [f, df, moebiusDerivVec_fst, moebiusDerivVec_snd, h10, h11]; norm_num)
  · intro hσσ g y _ hD; exact isConformalSqAt_ephDistSq_of_mul_eq_one hσσ g y hD.ne'

/-- Proposition 5.1(1): sharp `SL(2, ℝ)`-conformality of `parabolicDistSq` (Definition 5.4). -/
theorem isSL2ConformalSq_parabolicDistSq_iff (σ : ℝ) :
    IsSL2ConformalSq σ parabolicDistSq ↔ σ = 0 := by
  constructor
  · intro hconf; by_contra hσ
    obtain ⟨hc_pos, h10, h11, hD_pos⟩ := neg_c_denom_pos σ
    set c := 1 / (2 * (1 + |σ|)); let g := subgroupN' (-c)
    obtain ⟨_, κ, hκ_pos, hκ⟩ := hconf g (0, 1) one_pos hD_pos
    let w : ℝ × ℝ := (1, (1 + σ * c ^ 2) / (2 * σ * c))
    have hw : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        parabolicDistSq (0, 1) (0 + t * w.1, 1 + t * w.2) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [parabolicDistSq_def]; simpa [w] using pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht)
    obtain ⟨hs1, _⟩ := tendsto_moebiusAct_slopes σ g (0, 1) w hD_pos.ne'
    have hdu0 : (moebiusDerivVec σ g (0, 1) w).1 = 0 := by
      simp only [moebiusDerivVec_fst, g, h10, h11, w]
      field_simp [mul_ne_zero (mul_ne_zero two_ne_zero hσ) hc_pos.ne']; ring
    rw [hdu0] at hs1
    have hzero : Filter.Tendsto (fun t : ℝ => parabolicDistSq (moebiusAct σ g (0, 1))
        (moebiusAct σ g (0 + t * w.1, 1 + t * w.2)) /
        parabolicDistSq (0, 1) (0 + t * w.1, 1 + t * w.2)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hsq := hs1.pow 2; rw [zero_pow two_ne_zero] at hsq
      refine hsq.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
      rw [parabolicDistSq_def, parabolicDistSq_def]
      simp only [w]; field_simp [Set.mem_compl_singleton_iff.mp ht]; ring
    linarith [tendsto_nhds_unique (hκ w hw) hzero]
  · rintro rfl g y _ hD
    rw [show parabolicDistSq = fun p q : ℝ × ℝ => (p.1 - q.1) ^ 2 - 0 * (p.2 - q.2) ^ 2 by
      funext p q; simp [parabolicDistSq_def]]
    exact isConformalSqAt_quadForm 0 g y hD.ne'

/-- Non-conformality from a purely vertical linear slope `C * p.2 * dv` (`C ≠ 0`). -/
private lemma not_isSL2ConformalSq_of_vertical_slope {σ : ℝ} (dSq : ℝ × ℝ → ℝ × ℝ → ℝ)
    (C : ℝ) (hC : C ≠ 0)
    (hslope : ∀ (p : ℝ × ℝ), 0 < p.2 → ∀ (q : ℝ → ℝ × ℝ) (du dv : ℝ),
      Filter.Tendsto (fun t => ((q t).1 - p.1) / t) (nhdsWithin 0 {0}ᶜ) (nhds du) →
      Filter.Tendsto (fun t => ((q t).2 - p.2) / t) (nhdsWithin 0 {0}ᶜ) (nhds dv) →
      Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1) →
      Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2) →
      Filter.Tendsto (fun t => dSq p (q t) / t) (nhdsWithin 0 {0}ᶜ) (nhds (C * p.2 * dv))) :
    ¬ IsSL2ConformalSq σ dSq := by
  intro hconf; obtain ⟨hc_pos, h10, h11, hD_pos⟩ := neg_c_denom_pos σ
  set c := 1 / (2 * (1 + |σ|)); let g := subgroupN' (-c)
  obtain ⟨_, κ, hκ_pos, hκ⟩ := hconf g (0, 1) one_pos hD_pos
  have hgy2_pos : 0 < (moebiusAct σ g (0, 1)).2 := by
    rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]; exact div_pos one_pos hD_pos
  let w : ℝ × ℝ := ((1 + σ * c ^ 2) / (2 * c), 1)
  obtain ⟨hl1, hl2, h1_w, h2_w⟩ := tendsto_linear_ray (0, 1) w
  have hden_sl := hslope (0, 1) one_pos (fun t => (0 + t * w.1, 1 + t * w.2)) w.1 w.2
    hl1 hl2 h1_w h2_w
  have hC_ne : C * (0, 1).2 * w.2 ≠ 0 := by simp only [w, mul_one]; exact hC
  have hw : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dSq (0, 1) (0 + t * w.1, 1 + t * w.2) ≠ 0 := by
    filter_upwards [hden_sl.eventually_ne hC_ne] with t ht h0; rw [h0, zero_div] at ht; exact ht rfl
  obtain ⟨hgu, hgv⟩ := tendsto_moebiusAct_at σ g (0, 1) w hD_pos.ne'
  obtain ⟨hs1, hs2⟩ := tendsto_moebiusAct_slopes σ g (0, 1) w hD_pos.ne'
  have hdv0 : (moebiusDerivVec σ g (0, 1) w).2 = 0 := by
    simp only [moebiusDerivVec_snd, g, h10, h11, w]; field_simp [hc_pos.ne']; ring
  rw [hdv0] at hs2
  have hnum_sl := hslope (moebiusAct σ g (0, 1)) hgy2_pos
    (fun t => moebiusAct σ g (0 + t * w.1, 1 + t * w.2))
    (moebiusDerivVec σ g (0, 1) w).1 0 hs1 hs2 hgu hgv
  rw [mul_zero] at hnum_sl
  have hzero : Filter.Tendsto (fun t : ℝ => dSq (moebiusAct σ g (0, 1))
      (moebiusAct σ g (0 + t * w.1, 1 + t * w.2)) / dSq (0, 1) (0 + t * w.1, 1 + t * w.2))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hdiv := hnum_sl.div hden_sl hC_ne; rw [zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (Set.mem_compl_singleton_iff.mp ht)]
  linarith [tendsto_nhds_unique (hκ w hw) hzero]

/-- Convergence and eventual non-negativity of the focal radicand when `σ * σ_r = -1`. -/
private lemma tendsto_focalRad_of_mul_eq_neg_one {σ σ_r : ℝ} (hσσr : σ * σ_r = -1)
    (p : ℝ × ℝ) (hp : 0 < p.2) (q : ℝ → ℝ × ℝ)
    (hq1 : Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1))
    (hq2 : Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2)) :
    Filter.Tendsto (fun t => σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 -
        σ * σ_r * (q t).2 ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (p.2 ^ 2)) ∧
      (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        0 ≤ σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 - σ * σ_r * (q t).2 ^ 2) := by
  have hrad : Filter.Tendsto (fun t => σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 -
      σ * σ_r * (q t).2 ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (p.2 ^ 2)) := by
    convert ((((hq1.sub (tendsto_const_nhds (x := p.1))).pow 2).const_mul σ_r).add
      ((hq2.sub (tendsto_const_nhds (x := p.2))).pow 2)).sub
      ((hq2.pow 2).const_mul (σ * σ_r)) using 2; rw [hσσr]; ring
  exact ⟨hrad, (hrad.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
    (sq_pos_of_pos hp))).mono fun _ => le_of_lt⟩

/-- Proposition 5.1(2): sharp `SL(2, ℝ)`-conformality characterization for `lengthFromCenterSq`. -/
theorem isSL2ConformalSq_lengthFromCenterSq_iff (σ σ_r σ_c : ℝ) :
    IsSL2ConformalSq σ (lengthFromCenterSq σ σ_r σ_c) ↔
      2 * σ_r - σ - σ_c ≠ 0 ∨ (σ_r = σ ∧ σ_c = σ) := by
  constructor
  · intro hconf; by_contra hbad; push Not at hbad
    have hσr_ne : σ_r ≠ σ := fun h1 => hbad.2 h1 (by linarith [hbad.1])
    refine not_isSL2ConformalSq_of_vertical_slope _ (2 * (σ_r - σ))
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hσr_ne))
      (fun p _ q du dv hdu hdv hq1 hq2 => ?_) hconf
    have hcomb := ((hdu.mul (hq1.sub (tendsto_const_nhds (x := p.1)))).sub
      ((hdv.mul (hq2.sub (tendsto_const_nhds (x := p.2)))).const_mul σ)).add
      (hdv.const_mul (2 * (σ_r - σ) * p.2))
    rw [show du * (p.1 - p.1) - σ * (dv * (p.2 - p.2)) + 2 * (σ_r - σ) * p.2 * dv =
        2 * (σ_r - σ) * p.2 * dv by ring] at hcomb
    refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    rw [lengthFromCenterSq_def, show σ_c = 2 * σ_r - σ by linarith [hbad.1]]
    field_simp [Set.mem_compl_singleton_iff.mp ht]; ring
  · rintro (hne | ⟨h1, h2⟩) g y hy hD
    · set D := cliffNormSq (moebiusDenom σ g y)
      have hval_ne : (2 * σ_r - σ - σ_c) * y.2 ^ 2 ≠ 0 := mul_ne_zero hne (pow_ne_zero 2 hy.ne')
      have hcont_den : ∀ w : ℝ × ℝ, Filter.Tendsto
          (fun t : ℝ => lengthFromCenterSq σ σ_r σ_c y (y.1 + t * w.1, y.2 + t * w.2))
          (nhdsWithin 0 {0}ᶜ) (nhds ((2 * σ_r - σ - σ_c) * y.2 ^ 2)) := fun w => by
        convert ((by simp only [lengthFromCenterSq_def]; fun_prop :
          Continuous fun t : ℝ => lengthFromCenterSq σ σ_r σ_c y
            (y.1 + t * w.1, y.2 + t * w.2)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds using 2; rw [lengthFromCenterSq_def]; ring
      refine ⟨⟨(0, 0), (hcont_den (0, 0)).eventually_ne hval_ne⟩,
        1 / D ^ 2, div_pos one_pos (sq_pos_of_ne_zero hD.ne'), fun w _ => ?_⟩
      obtain ⟨hgu, hgv⟩ := tendsto_moebiusAct_at σ g y w hD.ne'
      have hnum : Filter.Tendsto (fun t : ℝ => lengthFromCenterSq σ σ_r σ_c (moebiusAct σ g y)
          (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)))
          (nhdsWithin 0 {0}ᶜ) (nhds ((2 * σ_r - σ - σ_c) * (moebiusAct σ g y).2 ^ 2)) := by
        simp only [lengthFromCenterSq_def]
        convert ((((tendsto_const_nhds (x := (moebiusAct σ g y).1)).sub hgu).pow 2).sub
            ((hgv.pow 2).const_mul σ)).add
          (hgv.const_mul (2 * σ_r * (moebiusAct σ g y).2)) |>.sub
            (tendsto_const_nhds (x := σ_c * (moebiusAct σ g y).2 ^ 2)) using 2; ring
      convert hnum.div (hcont_den w) hval_ne using 2
      rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]
      field_simp [hne, hy.ne', hD.ne']; exact (div_self (pow_ne_zero 2 hD.ne')).symm
    · rw [h1, h2, show lengthFromCenterSq σ σ σ = fun p q => (p.1 - q.1) ^ 2 - σ * (p.2 - q.2) ^ 2
        by funext p q; rw [lengthFromCenterSq_def]; ring]
      exact isConformalSqAt_quadForm σ g y hD.ne'

/-- Proposition 5.1(2) for all 18 properly defined EPH combinations (`σ_r ∈ {-1, 1}`, i.e.
excluding the parabolic-centre value `σ_r = 0` per Remark 5.2(2), `parabolic1.tex:2944–2947`):
`IsSL2ConformalSq σ (lengthFromCenterSq σ σ_r σ_c)` holds unconditionally. -/
theorem isSL2ConformalSq_lengthFromCenterSq_of_eph_nonzero {σ σ_r σ_c : ℝ}
    (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1) (hσr : σ_r = -1 ∨ σ_r = 1)
    (hσc : σ_c = -1 ∨ σ_c = 0 ∨ σ_c = 1) :
    IsSL2ConformalSq σ (lengthFromCenterSq σ σ_r σ_c) := by
  rw [isSL2ConformalSq_lengthFromCenterSq_iff]
  rcases hσ with rfl | rfl | rfl <;> rcases hσr with rfl | rfl <;>
    rcases hσc with rfl | rfl | rfl <;> norm_num

/-- Counterexample witness for Proposition 5.1(2) when evaluated at the parabolic-centre value
`σ_r = 0` excluded by Remark 5.2(2) (`parabolic1.tex:2944–2947`): Proposition 5.1(2) omits to
repeat the `σ_r ≠ 0` domain restriction when stating Eq. (5.5) for "any combination of values of
`σ`, `σ̆` and `σ̊`", whereas all 18 `σ_r ∈ {-1, 1}` cases are conformal
(`isSL2ConformalSq_lengthFromCenterSq_of_eph_nonzero`). -/
theorem errata_prop5_13_2_counterexample :
    ¬ IsSL2ConformalSq (-1) (lengthFromCenterSq (-1) 0 1) ∧
      ¬ IsSL2ConformalSq 1 (lengthFromCenterSq 1 0 (-1)) := by
  rw [isSL2ConformalSq_lengthFromCenterSq_iff, isSL2ConformalSq_lengthFromCenterSq_iff]; norm_num

/-- Proposition 5.1(3): `SL(2, ℝ)`-conformality of `lengthFromFocusSq` (`σ * σ_r = -1`). -/
theorem isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_neg_one {σ σ_r σ_c sign : ℝ}
    (hσσr : σ * σ_r = -1) (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1)
    (hσc : σ_c ≠ 3 * σ_r ∨ sign = 1) :
    IsSL2ConformalSq σ (lengthFromFocusSq σ σ_r σ_c sign) := by
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  intro g y hy hD; set D := cliffNormSq (moebiusDenom σ g y)
  have hgy2_eq : (moebiusAct σ g y).2 = y.2 / D := by
    rw [moebiusAct_snd, ← cliffNormSq_moebiusDenom]
  have hgy2_pos : 0 < (moebiusAct σ g y).2 := hgy2_eq ▸ div_pos hy hD
  set ε := σ_r * sign
  have hε_sq : ε ^ 2 = 1 := by simp only [ε]; linear_combination sign ^ 2 * hσr + hsign
  have hp_cont : ∀ (p : ℝ × ℝ) (hp : 0 < p.2) (q : ℝ → ℝ × ℝ),
      Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1) →
      Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2) →
      Filter.Tendsto (fun t => focalParam σ σ_r sign p (q t))
        (nhdsWithin 0 {0}ᶜ) (nhds (ε * p.2)) := fun p hp q hq1 hq2 => by
    have hrt := (tendsto_focalRad_of_mul_eq_neg_one hσσr p hp q hq1 hq2).1.sqrt
    rw [Real.sqrt_sq hp.le] at hrt; simp only [focalParam_def]
    convert (((hq2.sub (tendsto_const_nhds (x := p.2))).neg).add
      (hrt.const_mul sign)).const_mul σ_r using 2; simp [ε, mul_assoc]
  by_cases hconst : σ_r - σ_c - 2 * ε ≠ 0
  · have hval_ne : (σ_r - σ_c - 2 * ε) * y.2 ^ 2 ≠ 0 := mul_ne_zero hconst (pow_ne_zero 2 hy.ne')
    have hden_lim : ∀ w : ℝ × ℝ, Filter.Tendsto
        (fun t : ℝ => lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * w.1, y.2 + t * w.2))
        (nhdsWithin 0 {0}ᶜ) (nhds ((σ_r - σ_c - 2 * ε) * y.2 ^ 2)) := fun w => by
      obtain ⟨_, _, h1, h2⟩ := tendsto_linear_ray y w
      have hp := hp_cont y hy (fun t => (y.1 + t * w.1, y.2 + t * w.2)) h1 h2
      simp_rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]
      convert ((hp.pow 2).const_mul (σ_r - σ_c)).sub (hp.const_mul (2 * y.2)) using 2
      linear_combination -(σ_r - σ_c) * y.2 ^ 2 * hε_sq
    refine ⟨⟨(0, 0), (hden_lim (0, 0)).eventually_ne hval_ne⟩,
      1 / D ^ 2, div_pos one_pos (sq_pos_of_ne_zero hD.ne'), fun w _ => ?_⟩
    obtain ⟨hgu, hgv⟩ := tendsto_moebiusAct_at σ g y w hD.ne'
    have hp_g := hp_cont (moebiusAct σ g y) hgy2_pos _ hgu hgv
    have hnum_lim : Filter.Tendsto (fun t : ℝ => lengthFromFocusSq σ σ_r σ_c sign
        (moebiusAct σ g y) (moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2)))
        (nhdsWithin 0 {0}ᶜ) (nhds ((σ_r - σ_c - 2 * ε) * (moebiusAct σ g y).2 ^ 2)) := by
      simp_rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]
      convert ((hp_g.pow 2).const_mul (σ_r - σ_c)).sub
        (hp_g.const_mul (2 * (moebiusAct σ g y).2)) using 2
      linear_combination -(σ_r - σ_c) * (moebiusAct σ g y).2 ^ 2 * hε_sq
    convert hnum_lim.div (hden_lim w) hval_ne using 2
    rw [hgy2_eq]; field_simp [hconst, hy.ne', hD.ne']
  · push Not at hconst
    have hsign1 : sign = 1 := (sq_eq_one_iff.mp hsign).resolve_right fun hsm1 =>
      hσc.elim (fun h => h (by simp only [ε, hsm1] at hconst; linarith)) (fun h => by linarith)
    have hσc_eq : σ_c = -σ_r := by simp only [ε, hsign1, mul_one] at hconst; linarith
    have hrat_slope : ∀ (p : ℝ × ℝ) (hp : 0 < p.2) (q : ℝ → ℝ × ℝ) (du dv : ℝ),
        Filter.Tendsto (fun t => ((q t).1 - p.1) / t) (nhdsWithin 0 {0}ᶜ) (nhds du) →
        Filter.Tendsto (fun t => ((q t).2 - p.2) / t) (nhdsWithin 0 {0}ᶜ) (nhds dv) →
        Filter.Tendsto (fun t => (q t).1) (nhdsWithin 0 {0}ᶜ) (nhds p.1) →
        Filter.Tendsto (fun t => (q t).2) (nhdsWithin 0 {0}ᶜ) (nhds p.2) →
        Filter.Tendsto (fun t => lengthFromFocusSq σ σ_r σ_c sign p (q t) / t ^ 2)
          (nhdsWithin 0 {0}ᶜ) (nhds (du ^ 2 - σ * dv ^ 2)) := by
      intro p hp q du dv hdu hdv hq1 hq2
      set rad : ℝ → ℝ := fun t =>
        σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 - σ * σ_r * (q t).2 ^ 2
      obtain ⟨hrad_lim, hrad_pos⟩ := tendsto_focalRad_of_mul_eq_neg_one hσσr p hp q hq1 hq2
      have hsum_lim : Filter.Tendsto (fun t => Real.sqrt (rad t) + (q t).2)
          (nhdsWithin 0 {0}ᶜ) (nhds (2 * p.2)) := by
        have hrt := hrad_lim.sqrt; rw [Real.sqrt_sq hp.le] at hrt; convert hrt.add hq2 using 2; ring
      have h2p_ne : 2 * p.2 ≠ 0 := mul_ne_zero two_ne_zero hp.ne'
      have hp_lim := hp_cont p hp q hq1 hq2; rw [show ε = σ_r by simp [ε, hsign1]] at hp_lim
      have hcomb : Filter.Tendsto (fun t => 2 * σ_r * focalParam σ σ_r sign p (q t) *
          ((((q t).1 - p.1) / t) ^ 2 - σ * (((q t).2 - p.2) / t) ^ 2) /
            (Real.sqrt (rad t) + (q t).2)) (nhdsWithin 0 {0}ᶜ) (nhds (du ^ 2 - σ * dv ^ 2)) := by
        convert ((hp_lim.const_mul (2 * σ_r)).mul ((hdu.pow 2).sub ((hdv.pow 2).const_mul σ))).div
          hsum_lim h2p_ne using 2
        rw [show 2 * σ_r * (σ_r * p.2) * (du ^ 2 - σ * dv ^ 2) =
            (2 * p.2) * (σ_r ^ 2 * (du ^ 2 - σ * dv ^ 2)) by ring,
          mul_div_cancel_left₀ _ h2p_ne, hσr, one_mul]
      refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin, hrad_pos,
        hsum_lim.eventually_ne h2p_ne] with t ht hnn hsum_ne
      have hsq_rad : Real.sqrt (rad t) ^ 2 = rad t := Real.sq_sqrt hnn
      set pf := focalParam σ σ_r sign p (q t)
      have hpf_diff : pf - σ_r * p.2 = σ_r * (Real.sqrt (rad t) - (q t).2) := by
        simp only [pf, focalParam_def, hsign1, rad]; ring
      have hdiff_sq : (Real.sqrt (rad t) - (q t).2) * (Real.sqrt (rad t) + (q t).2) =
          σ_r * (((q t).1 - p.1) ^ 2 - σ * ((q t).2 - p.2) ^ 2) := by
        simp only [rad] at hsq_rad
        linear_combination hsq_rad + (((q t).2 - p.2) ^ 2 - (q t).2 ^ 2) * hσσr
      have hnum_id : ((σ_r - -σ_r) * pf ^ 2 - 2 * p.2 * pf) * (Real.sqrt (rad t) + (q t).2) =
          2 * σ_r * pf * (((q t).1 - p.1) ^ 2 - σ * ((q t).2 - p.2) ^ 2) := by
        rw [show (σ_r - -σ_r) * pf ^ 2 - 2 * p.2 * pf = 2 * σ_r * pf * (pf - σ_r * p.2) by
            linear_combination 2 * pf * p.2 * hσr,
          mul_assoc (2 * σ_r * pf), hpf_diff, mul_assoc σ_r, hdiff_sq]
        linear_combination 2 * pf * (σ_r * ((q t).1 - p.1) ^ 2 - σ * σ_r * ((q t).2 - p.2) ^ 2) *
          hσr
      rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def, hσc_eq]
      field_simp [Set.mem_compl_singleton_iff.mp ht, hsum_ne]; linear_combination -hnum_id
    have hw_10 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        lengthFromFocusSq σ σ_r σ_c sign y (y.1 + t * 1, y.2 + t * 0) ≠ 0 := by
      obtain ⟨hl1, hl2, hq1, hq2⟩ := tendsto_linear_ray y (1, 0)
      filter_upwards [(hrat_slope y hy (fun t => (y.1 + t * 1, y.2 + t * 0)) 1 0
        hl1 hl2 hq1 hq2).eventually_ne (by norm_num : (1 : ℝ) ^ 2 - σ * 0 ^ 2 ≠ 0)] with t ht h0
      rw [h0, zero_div] at ht; exact ht rfl
    refine ⟨⟨(1, 0), hw_10⟩, 1 / D ^ 2, div_pos one_pos (sq_pos_of_ne_zero hD.ne'), fun w hw => ?_⟩
    obtain ⟨hl1, hl2, hq1, hq2⟩ := tendsto_linear_ray y w
    have hden_sl := hrat_slope y hy (fun t => (y.1 + t * w.1, y.2 + t * w.2)) w.1 w.2
      hl1 hl2 hq1 hq2
    have hw_quad : w.1 ^ 2 - σ * w.2 ^ 2 ≠ 0 := fun h0 => by
      obtain ⟨t, ht, hpos⟩ := (hw.and (hq2.eventually (isOpen_Ioi.mem_nhds hy))).exists
      apply ht
      rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def, hσc_eq,
        focalParam_def, hsign1,
        show σ_r * ((y.1 + t * w.1) - y.1) ^ 2 + ((y.2 + t * w.2) - y.2) ^ 2 -
            σ * σ_r * (y.2 + t * w.2) ^ 2 = (y.2 + t * w.2) ^ 2 by
          linear_combination σ_r * t ^ 2 * h0 + (t ^ 2 * w.2 ^ 2 - (y.2 + t * w.2) ^ 2) * hσσr,
        Real.sqrt_sq hpos.le]
      linear_combination 2 * σ_r * y.2 ^ 2 * hσr
    obtain ⟨hs1, hs2⟩ := tendsto_moebiusAct_slopes σ g y w hD.ne'
    obtain ⟨hgu, hgv⟩ := tendsto_moebiusAct_at σ g y w hD.ne'
    have hnum_sl := hrat_slope (moebiusAct σ g y) hgy2_pos
      (fun t => moebiusAct σ g (y.1 + t * w.1, y.2 + t * w.2))
      (moebiusDerivVec σ g y w).1 (moebiusDerivVec σ g y w).2 hs1 hs2 hgu hgv
    rw [moebiusDerivVec_quadForm σ g y w hD.ne'] at hnum_sl
    have hdiv := hnum_sl.div hden_sl hw_quad
    rw [show (w.1 ^ 2 - σ * w.2 ^ 2) / D ^ 2 / (w.1 ^ 2 - σ * w.2 ^ 2) = 1 / D ^ 2 by
      field_simp [hw_quad]] at hdiv
    refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ht))]

/-- Parabolic coordinate formula for `moebiusAct 0 (subgroupN' (-1))`. -/
private lemma moebiusAct_parab_subgroupN' {t v : ℝ} (ht1 : t + 1 ≠ 0) :
    moebiusAct 0 (subgroupN' (-1 : ℝ)) (t, v) = (t / (t + 1), v / (t + 1) ^ 2) := by
  ext <;> [rw [moebiusAct_fst, subgroupN'_entry_00, subgroupN'_entry_01, subgroupN'_entry_10,
      subgroupN'_entry_11]; rw [moebiusAct_snd, subgroupN'_entry_10, subgroupN'_entry_11]] <;>
    · field_simp [ht1]; ring

/-- Auxiliary parabolic focal-slope limit for `lengthFromFocusSq 0 σ_r σ_c sign`. -/
private lemma tendsto_lengthFromFocusSq_parabolic_div_t {F : Filter ℝ}
    (hF : F ≤ nhdsWithin 0 {0}ᶜ) (σ_r σ_c sign : ℝ) (hσr : σ_r ≠ 0) (q : ℝ → ℝ × ℝ) (L : ℝ)
    (hpf : Filter.Tendsto (fun t => focalParam 0 σ_r sign (0, 1) (q t) / t) F (nhds L)) :
    Filter.Tendsto (fun t => lengthFromFocusSq 0 σ_r σ_c sign (0, 1) (q t) / t) F
      (nhds (-2 * L)) := by
  have hid : Filter.Tendsto (fun t : ℝ => t) F (nhds 0) :=
    (continuousAt_id : ContinuousAt (fun t : ℝ => t) 0).tendsto.mono_left
      (hF.trans nhdsWithin_le_nhds)
  have hcomb := (((hpf.mul hid).const_mul (σ_r - σ_c)).sub (tendsto_const_nhds (x := 2))).mul hpf
  rw [mul_zero, mul_zero, zero_sub] at hcomb
  refine hcomb.congr' ?_; filter_upwards [hF self_mem_nhdsWithin] with t ht
  rw [lengthFromFocusSq_of_ne_zero 0 hσr, lengthFromFocusFormula_def]
  field_simp [Set.mem_compl_singleton_iff.mp ht]

/-- Non-conformality of `lengthFromFocusSq 0 σ_r σ_c sign` in the parabolic point space
(`σ = 0`, `σ_r² = 1`, `sign² = 1`): for `σ_r = 1`, the one-sided limits of the `subgroupN' (-1)`
ratio at `(0, 1)` along `(1, 0)` differ by `4 * sign ≠ 0`, while for `σ_r = -1`, along `(1, 1)`
the focal radicand vanishes identically and the `subgroupN' (-1)` ratio tends to `-1 < 0`. -/
theorem not_isSL2ConformalSq_lengthFromFocusSq_parabolic {σ_r σ_c sign : ℝ}
    (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1) :
    ¬ IsSL2ConformalSq 0 (lengthFromFocusSq 0 σ_r σ_c sign) := by
  intro hconf; let g := subgroupN' (-1 : ℝ)
  have hD_pos : 0 < cliffNormSq (moebiusDenom 0 g (0, 1)) :=
    (moebiusAct_subgroupN'_fix_vertical (-1 : ℝ) (1 : ℝ)).1.symm ▸ one_pos
  have hgy : moebiusAct 0 g (0, 1) = (0, 1) :=
    (moebiusAct_subgroupN'_fix_vertical (-1 : ℝ) (1 : ℝ)).2
  have hsign_ne : sign ≠ 0 := fun h0 => by simp [h0] at hsign
  obtain ⟨_, κ, hκ_pos, hκ⟩ := hconf g (0, 1) one_pos hD_pos
  rcases sq_eq_one_iff.mp hσr with rfl | rfl
  · have hIoi : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
      nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
    have hIoi_ne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hden_abs : Filter.Tendsto
        (fun t : ℝ => lengthFromFocusSq 0 1 σ_c sign (0, 1) (0 + t * 1, 1 + t * 0) / |t|)
        (nhdsWithin 0 {0}ᶜ) (nhds (-2 * sign)) := by
      refine (by
          convert ((by fun_prop : Continuous fun t : ℝ => (1 - σ_c) * |t| - 2 * sign).continuousAt
            (x := 0)).tendsto.mono_left nhdsWithin_le_nhds using 2; simp :
        Filter.Tendsto (fun t : ℝ => (1 - σ_c) * |t| - 2 * sign) (nhdsWithin 0 {0}ᶜ)
          (nhds (-2 * sign))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpf : focalParam 0 1 sign (0, 1) (0 + t * 1, 1 + t * 0) = sign * |t| := by
        simp [focalParam_def, Real.sqrt_sq_eq_abs]
      rw [lengthFromFocusSq_of_ne_zero 0 one_ne_zero, lengthFromFocusFormula_def, hpf, mul_pow,
        hsign, one_mul]
      field_simp [abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)]
    have hw : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        lengthFromFocusSq 0 1 σ_c sign (0, 1) (0 + t * 1, 1 + t * 0) ≠ 0 := by
      filter_upwards [hden_abs.eventually_ne (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hsign_ne)]
        with t ht h0; rw [h0, zero_div] at ht; exact ht rfl
    have hsided : ∀ (F : Filter ℝ) (hF : F ≤ nhdsWithin 0 {0}ᶜ) (sgn : ℝ),
        sgn ^ 2 = 1 → (∀ᶠ t in F, 0 < sgn * t) →
        Filter.Tendsto (fun t : ℝ =>
            lengthFromFocusSq 0 1 σ_c sign (0, 1) (moebiusAct 0 g (0 + t * 1, 1 + t * 0)) /
              lengthFromFocusSq 0 1 σ_c sign (0, 1) (0 + t * 1, 1 + t * 0))
          F (nhds ((2 + sign * sgn * Real.sqrt 5) / (sign * sgn))) := by
      intro F hF sgn hsgn2 hst
      have hsgn_ne : sgn ≠ 0 := fun h0 => by simp [h0] at hsgn2
      have hgt : ∀ᶠ t : ℝ in F, -1 < t :=
        (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono (hF.trans nhdsWithin_le_nhds)
      have habs_fn : ∀ {t : ℝ}, 0 < sgn * t → |t| = sgn * t := fun {t} hst_t => by
        rcases sq_eq_one_iff.mp hsgn2 with rfl | rfl <;>
          [exact (abs_of_pos (by linarith)).trans (by ring);
           exact (abs_of_neg (by linarith)).trans (by ring)]
      have hlim : Filter.Tendsto (fun t : ℝ =>
          (t + 2 + sign * sgn * Real.sqrt ((t + 1) ^ 2 + (t + 2) ^ 2)) / (t + 1) ^ 2)
          F (nhds (2 + sign * sgn * Real.sqrt 5)) := by
        convert (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num) :
          ContinuousAt (fun t : ℝ => (t + 2 + sign * sgn *
            Real.sqrt ((t + 1) ^ 2 + (t + 2) ^ 2)) / (t + 1) ^ 2) 0).tendsto.mono_left
          (hF.trans nhdsWithin_le_nhds) using 2; norm_num
      have hpf : Filter.Tendsto (fun t : ℝ =>
          focalParam 0 1 sign (0, 1) (moebiusAct 0 g (0 + t * 1, 1 + t * 0)) / t)
          F (nhds (2 + sign * sgn * Real.sqrt 5)) := by
        refine hlim.congr' ?_; filter_upwards [hF self_mem_nhdsWithin, hgt, hst] with t ht _ hst_t
        have ht1 : t + 1 ≠ 0 := by linarith
        have hrad : 1 * (t / (t + 1) - 0) ^ 2 + (1 / (t + 1) ^ 2 - 1) ^ 2 -
            0 * 1 * (1 / (t + 1) ^ 2) ^ 2 =
            (t / (t + 1) ^ 2) ^ 2 * ((t + 1) ^ 2 + (t + 2) ^ 2) := by field_simp [ht1]; ring
        rw [show (0 + t * 1, 1 + t * 0) = (t, 1) by ext <;> ring,
          moebiusAct_parab_subgroupN' ht1, focalParam_def, hrad, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero ht1), habs_fn hst_t]
        field_simp [Set.mem_compl_singleton_iff.mp ht, ht1]; ring
      have hnum := tendsto_lengthFromFocusSq_parabolic_div_t hF 1 σ_c sign one_ne_zero _ _ hpf
      have hden : Filter.Tendsto (fun t : ℝ =>
          lengthFromFocusSq 0 1 σ_c sign (0, 1) (0 + t * 1, 1 + t * 0) / t)
          F (nhds (-2 * (sign * sgn))) := by
        have hm := (hden_abs.mono_left hF).mul_const sgn
        rw [show (-2 * sign) * sgn = -2 * (sign * sgn) by ring] at hm
        refine hm.congr' ?_; filter_upwards [hF self_mem_nhdsWithin, hst] with t ht hst_t
        rw [habs_fn hst_t]; field_simp [Set.mem_compl_singleton_iff.mp ht, hsgn_ne]
      have hdiv := hnum.div hden (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
        (mul_ne_zero hsign_ne hsgn_ne))
      rw [show -2 * (2 + sign * sgn * Real.sqrt 5) / (-2 * (sign * sgn)) =
          (2 + sign * sgn * Real.sqrt 5) / (sign * sgn) by field_simp [hsign_ne, hsgn_ne]] at hdiv
      refine hdiv.congr' ?_; filter_upwards [hF self_mem_nhdsWithin] with t ht
      dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (Set.mem_compl_singleton_iff.mp ht)]
    have hIio : nhdsWithin (0 : ℝ) (Set.Iio 0) ≤ nhdsWithin 0 {0}ᶜ :=
      nhdsWithin_mono 0 fun _ hx => ne_of_lt hx
    have hIio_ne : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have heq1 := tendsto_nhds_unique (by simpa [hgy] using (hκ (1, 0) hw).mono_left hIoi)
      (hsided _ hIoi 1 (one_pow 2) (by filter_upwards [self_mem_nhdsWithin] with t ht; simpa))
    have heq2 := tendsto_nhds_unique (by simpa [hgy] using (hκ (1, 0) hw).mono_left hIio)
      (hsided _ hIio (-1) (by norm_num)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; simpa))
    rw [heq1] at heq2; simp only [mul_one, mul_neg_one] at heq2
    field_simp [hsign_ne] at heq2; linarith
  · let w : ℝ × ℝ := (1, 1)
    have hden_pf : Filter.Tendsto
        (fun t => focalParam 0 (-1) sign (0, 1) (0 + t * w.1, 1 + t * w.2) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
      rw [focalParam_def, show (-1 : ℝ) * (0 + t * w.1 - 0) ^ 2 + (1 + t * w.2 - 1) ^ 2 -
          0 * (-1) * (1 + t * w.2) ^ 2 = 0 by simp only [w]; ring, Real.sqrt_zero]
      simp only [w]; field_simp [Set.mem_compl_singleton_iff.mp ht]; ring
    have hden := tendsto_lengthFromFocusSq_parabolic_div_t le_rfl (-1) σ_c sign (by norm_num)
      _ 1 hden_pf
    rw [mul_one] at hden
    have hw : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (0 + t * w.1, 1 + t * w.2) ≠ 0 := by
      filter_upwards [hden.eventually_ne (by norm_num : (-2 : ℝ) ≠ 0)] with t ht h0
      rw [h0, zero_div] at ht; exact ht rfl
    have hnum_pf : Filter.Tendsto (fun t =>
        focalParam 0 (-1) sign (0, 1) (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
      have hlim : Filter.Tendsto (fun t : ℝ => (-1 : ℝ) / (t + 1)) (nhdsWithin 0 {0}ᶜ)
          (nhds (-1)) := by
        convert (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num) :
          ContinuousAt (fun t : ℝ => (-1 : ℝ) / (t + 1)) 0).tendsto.mono_left
          nhdsWithin_le_nhds using 2; norm_num
      refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds]
        with t ht ht1_lt
      have ht1 : t + 1 ≠ 0 := by linarith
      rw [show (0 + t * w.1, 1 + t * w.2) = (t, 1 + t) by simp only [w]; ext <;> ring,
        moebiusAct_parab_subgroupN' ht1, focalParam_def,
        show (-1 : ℝ) * (t / (t + 1) - 0) ^ 2 + ((1 + t) / (t + 1) ^ 2 - 1) ^ 2 -
          0 * (-1) * ((1 + t) / (t + 1) ^ 2) ^ 2 = 0 by field_simp [ht1]; ring, Real.sqrt_zero]
      field_simp [Set.mem_compl_singleton_iff.mp ht, ht1]; ring
    have hnum := tendsto_lengthFromFocusSq_parabolic_div_t le_rfl (-1) σ_c sign (by norm_num)
      _ (-1) hnum_pf
    have hneg1 : Filter.Tendsto (fun t : ℝ =>
        lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (moebiusAct 0 g (0 + t * w.1, 1 + t * w.2)) /
          lengthFromFocusSq 0 (-1) σ_c sign (0, 1) (0 + t * w.1, 1 + t * w.2))
        (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
      have hdiv := hnum.div hden (by norm_num)
      rw [show -2 * -1 / (-2 : ℝ) = -1 by norm_num] at hdiv
      refine hdiv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (Set.mem_compl_singleton_iff.mp ht)]
    linarith [tendsto_nhds_unique (by simpa [hgy] using hκ w hw) hneg1]

/-- Non-conformality of the `Real.sqrt`-totalized `lengthFromFocusSq σ σ_r σ_c sign` when
`σ * σ_r = 1` and `σ_r² = 1` (for the un-totalized real focal domain and complex extension, see
`not_isSL2RealFocalConformal_of_mul_eq_one` and `isSL2ComplexFocalConformal_of_mul_eq_one` in
`ArcLengthPerpendicularity`). -/
theorem not_isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_one {σ σ_r σ_c sign : ℝ}
    (hσσr : σ * σ_r = 1) (hσr : σ_r ^ 2 = 1) :
    ¬ IsSL2ConformalSq σ (lengthFromFocusSq σ σ_r σ_c sign) := by
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  refine not_isSL2ConformalSq_of_vertical_slope _ (2 * σ_r) (mul_ne_zero two_ne_zero hσr_ne)
    fun p hp q _ dv _ hdv hq1 hq2 => ?_
  set rad : ℝ → ℝ := fun t =>
    σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 - σ * σ_r * (q t).2 ^ 2
  have hrad_lim : Filter.Tendsto rad (nhdsWithin 0 {0}ᶜ) (nhds (-(p.2 ^ 2))) := by
    convert ((((hq1.sub (tendsto_const_nhds (x := p.1))).pow 2).const_mul σ_r).add
      ((hq2.sub (tendsto_const_nhds (x := p.2))).pow 2)).sub
      ((hq2.pow 2).const_mul (σ * σ_r)) using 2; rw [hσσr]; ring
  have hrad_nonpos : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, rad t ≤ 0 :=
    (hrad_lim.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds
      (neg_lt_zero.mpr (sq_pos_of_pos hp)))).mono fun _ => le_of_lt
  have hpf_div : Filter.Tendsto (fun t => focalParam σ σ_r sign p (q t) / t)
      (nhdsWithin 0 {0}ᶜ) (nhds (-σ_r * dv)) := by
    refine (hdv.const_mul (-σ_r)).congr' ?_; filter_upwards [hrad_nonpos] with t hle
    rw [focalParam_def, Real.sqrt_eq_zero_of_nonpos hle]; ring
  have hpf0 : Filter.Tendsto (fun t => focalParam σ σ_r sign p (q t))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hc := (hq2.sub (tendsto_const_nhds (x := p.2))).const_mul (-σ_r)
    rw [sub_self, mul_zero] at hc
    refine hc.congr' ?_; filter_upwards [hrad_nonpos] with t hle
    rw [focalParam_def, Real.sqrt_eq_zero_of_nonpos hle]; ring
  have hcomb := ((hpf0.const_mul (σ_r - σ_c)).sub (tendsto_const_nhds (x := 2 * p.2))).mul hpf_div
  rw [mul_zero, zero_sub, show -(2 * p.2) * (-σ_r * dv) = 2 * σ_r * p.2 * dv by ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards with t
  rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def]; ring

/-- Non-conformality of `lengthFromFocusSq σ σ_r σ_c sign` in the exceptional case
`σ * σ_r = -1`, `σ_r² = 1`, `σ_c = 3 * σ_r`, and `sign = -1`: the constant term of
`lengthFromFocusSq` vanishes identically, leaving a linear slope `-4 * σ_r * p.2 * dv` whose
ratio under `subgroupN' (-c)` along `w = ((1 + σ c²) / (2 c), 1)` tends to `0`. -/
theorem not_isSL2ConformalSq_lengthFromFocusSq_exceptional {σ σ_r σ_c sign : ℝ}
    (hσσr : σ * σ_r = -1) (hσr : σ_r ^ 2 = 1) (hσc : σ_c = 3 * σ_r) (hsign : sign = -1) :
    ¬ IsSL2ConformalSq σ (lengthFromFocusSq σ σ_r σ_c sign) := by
  have hσr_ne : σ_r ≠ 0 := fun h0 => by simp [h0] at hσr
  refine not_isSL2ConformalSq_of_vertical_slope _ (-4 * σ_r)
    (mul_ne_zero (by norm_num) hσr_ne) fun p hp q _ dv hdu hdv hq1 hq2 => ?_
  set rad : ℝ → ℝ := fun t =>
    σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 - σ * σ_r * (q t).2 ^ 2
  obtain ⟨hrad_lim, hrad_nn⟩ := tendsto_focalRad_of_mul_eq_neg_one hσσr p hp q hq1 hq2
  have hrt := hrad_lim.sqrt; rw [Real.sqrt_sq hp.le] at hrt
  have hsum_lim : Filter.Tendsto (fun t => Real.sqrt (rad t) + (q t).2)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * p.2)) := by convert hrt.add hq2 using 2; ring
  have h2p_ne : 2 * p.2 ≠ 0 := mul_ne_zero two_ne_zero hp.ne'
  have hpf_lim : Filter.Tendsto (fun t => focalParam σ σ_r sign p (q t))
      (nhdsWithin 0 {0}ᶜ) (nhds (-σ_r * p.2)) := by
    have hc := (((hq2.sub (tendsto_const_nhds (x := p.2))).neg).sub hrt).const_mul σ_r
    rw [show σ_r * (-(p.2 - p.2) - p.2) = -σ_r * p.2 by ring] at hc
    refine hc.congr' ?_; filter_upwards with t; rw [focalParam_def, hsign]; ring
  have hrem : Filter.Tendsto (fun t =>
      (σ_r * (((q t).1 - p.1) / t) * ((q t).1 - p.1) +
        (((q t).2 - p.2) / t) * ((q t).2 - p.2)) / (Real.sqrt (rad t) + (q t).2))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hnum := ((hdu.const_mul σ_r).mul (hq1.sub (tendsto_const_nhds (x := p.1)))).add
      (hdv.mul (hq2.sub (tendsto_const_nhds (x := p.2))))
    rw [sub_self, sub_self, mul_zero, mul_zero, add_zero] at hnum
    convert hnum.div hsum_lim h2p_ne using 2; rw [zero_div]
  have hcomb := (hpf_lim.const_mul (-2 : ℝ)).mul ((hdv.const_mul (-2 : ℝ)).sub hrem)
  rw [sub_zero, show -2 * (-σ_r * p.2) * (-2 * dv) = -4 * σ_r * p.2 * dv by ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin, hrad_nn,
    hsum_lim.eventually_ne h2p_ne] with t ht hnn hsum_ne
  have hsq_rad : Real.sqrt (rad t) ^ 2 = rad t := Real.sq_sqrt hnn
  set pf := focalParam σ σ_r sign p (q t)
  have hpf_eq : σ_r * pf + p.2 = -2 * ((q t).2 - p.2) - (Real.sqrt (rad t) - (q t).2) := by
    simp only [pf, focalParam_def, hsign]
    linear_combination (-((q t).2 - p.2) - Real.sqrt (rad t)) * hσr
  have hdiff_sq : (Real.sqrt (rad t) - (q t).2) * (Real.sqrt (rad t) + (q t).2) =
      σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2 := by
    simp only [rad] at hsq_rad; linear_combination hsq_rad - (q t).2 ^ 2 * hσσr
  have hnum_id : ((σ_r - 3 * σ_r) * pf ^ 2 - 2 * p.2 * pf) * (Real.sqrt (rad t) + (q t).2) =
      -2 * pf * (-2 * ((q t).2 - p.2) * (Real.sqrt (rad t) + (q t).2) -
        (σ_r * ((q t).1 - p.1) ^ 2 + ((q t).2 - p.2) ^ 2)) := by
    rw [← hdiff_sq, show -2 * ((q t).2 - p.2) * (Real.sqrt (rad t) + (q t).2) -
        (Real.sqrt (rad t) - (q t).2) * (Real.sqrt (rad t) + (q t).2) =
        (-2 * ((q t).2 - p.2) - (Real.sqrt (rad t) - (q t).2)) *
          (Real.sqrt (rad t) + (q t).2) by ring, ← hpf_eq]; ring
  rw [lengthFromFocusSq_of_ne_zero σ hσr_ne, lengthFromFocusFormula_def, hσc]
  field_simp [Set.mem_compl_singleton_iff.mp ht, hsum_ne]; linear_combination -hnum_id

/-- Proposition 5.1(3): sharp `SL(2, ℝ)`-conformality of `lengthFromFocusSq σ σ_r σ_c sign`
in the real-domain regime `σ * σ_r ≠ 1` across `σ ∈ {-1, 0, 1}`, `σ_r² = 1`, `sign² = 1`, and
`σ_c : ℝ` (for `σ * σ_r = 1`, see `no_real_focalCycle_of_mul_eq_one`, `isSL2RealFocalConformal_iff`,
and `isSL2ComplexFocalConformal_of_mul_eq_one` in `ArcLengthPerpendicularity`). -/
theorem isSL2ConformalSq_lengthFromFocusSq_iff {σ σ_r σ_c sign : ℝ}
    (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1) (hσr : σ_r ^ 2 = 1) (hsign : sign ^ 2 = 1)
    (hσσr_ne : σ * σ_r ≠ 1) :
    IsSL2ConformalSq σ (lengthFromFocusSq σ σ_r σ_c sign) ↔
      σ * σ_r = -1 ∧ (σ_c ≠ 3 * σ_r ∨ sign = 1) := by
  constructor
  · intro hconf
    have hσσr : σ * σ_r = -1 := by
      rcases hσ with rfl | rfl | rfl
      · rcases sq_eq_one_iff.mp hσr with rfl | rfl <;>
          [norm_num; exact absurd (by norm_num) hσσr_ne]
      · exact absurd hconf (not_isSL2ConformalSq_lengthFromFocusSq_parabolic hσr hsign)
      · rcases sq_eq_one_iff.mp hσr with rfl | rfl <;>
          [exact absurd (by norm_num) hσσr_ne; norm_num]
    refine ⟨hσσr, ?_⟩; by_contra hbad; push Not at hbad
    exact not_isSL2ConformalSq_lengthFromFocusSq_exceptional hσσr hσr hbad.1
      ((sq_eq_one_iff.mp hsign).resolve_left hbad.2) hconf
  · rintro ⟨hσσr, hσc⟩
    exact isSL2ConformalSq_lengthFromFocusSq_of_mul_eq_neg_one hσσr hσr hsign hσc

end ConformalityAndArcLength

end Papers.arxiv_math_0512416
