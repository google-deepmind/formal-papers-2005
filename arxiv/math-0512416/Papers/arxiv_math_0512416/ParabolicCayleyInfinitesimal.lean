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

public import Papers.arxiv_math_0512416.GlobalCayley
public import Papers.arxiv_math_0512416.InfinitesimalCycles

/-!
# Cayley Transforms of Cycles and Infinitesimal-Radius Covariance

This module formalizes §8.3 (`parabolic1.tex:4406–4492`: Lemma 8.5, Corollary 8.1, and
Lemma 8.6) of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of Invariants*
(`arXiv:math/0512416`) under standard Lean axioms:

1. **Cayley transforms on cycles (Lemma 8.5)**:
   `unitBoundaryCycle`, `cayleyCycleHat`, `cayleyCycle`, `cayleyCycle_properties` (double-reflection
   factorization and point-cycle covariance for `σ² = 1`), `parabCayleyCycle`,
   `parabCayleyCycleLinearEquiv`, and `parabCayleyCycle_properties` (exact quadric covariance and
   non-preservation of zero-`p`-determinant cycles).
2. **`A`- and `K`-orbit parabolic Cayley geometry (Corollary 8.1)**:
   `aOrbitLineCycle`, `parabCayley_aOrbits_properties`, and `parabCayley_kOrbits_focalLength`.
3. **Exact algebraic covariance identities**:
   `cycleDet_parabCayleyCycle` and `cycleConjCoeffs_parabCayleyCycle_n_sub`, showing that the
   parabolic Cayley transform shifts the `n`-entry of `cycleConjCoeffs σ_c 1 1 c₁ c₂` by
   `-2 * c₁.n ^ 2 * (c₂.k + σ_c * c₂.m - 2 * σ_c * c₂.n)`.
4. **Invariance of infinitesimal-radius cycles and foci under `parabCayleyCycle`**:
   `infCycle_parabCayleyCycle_properties` establishes that `parabCayleyCycle (σ_c : ℝ*) c` remains
   an infinitesimal-radius cycle (`IsBigOEps 2` determinant, exact order `Θ(ε²)` whenever
   `1 + σ_c * u₀ ^ 2 - v₀ ≠ 0`) whose `σ_r`-focus stays within `O(ε²)` of
   `parabCayleyAct σ_c (u₀, v₀)`.
5. **Focal orthogonality covariance for infinitesimal cycles (Lemma 8.6) and non-infinitesimal
   counterexamples**:
   `infCycle_parabCayleyCycle_fOrthogonal_iff` proves that both normalized focal-orthogonality
   residuals (`2 * v₀ / ε²` scaling and division by `c.n`) are preserved up to `O(ε²)` by
   `parabCayleyCycle`, yielding the exact equivalence with incidence of the transformed cycle at
   `parabCayleyAct σ_c (u₀, v₀)`; `parabCayleyCycle_generic_not_preserve_fOrthogonal` witnesses that
   focal orthogonality is not preserved for generic non-infinitesimal cycles.

## Main declarations

- `Papers.arxiv_math_0512416.unitBoundaryCycle`, `Papers.arxiv_math_0512416.cayleyCycleHat`,
  `Papers.arxiv_math_0512416.cayleyCycle`, `Papers.arxiv_math_0512416.cayleyCycle_properties`,
  `Papers.arxiv_math_0512416.parabCayleyCycle`,
  `Papers.arxiv_math_0512416.parabCayleyCycleLinearEquiv`,
  `Papers.arxiv_math_0512416.parabCayleyCycle_properties`.
- `Papers.arxiv_math_0512416.aOrbitLineCycle`,
  `Papers.arxiv_math_0512416.parabCayley_aOrbits_properties`,
  `Papers.arxiv_math_0512416.parabCayley_kOrbits_focalLength`.
- `Papers.arxiv_math_0512416.cycleDet_parabCayleyCycle`,
  `Papers.arxiv_math_0512416.cycleConjCoeffs_parabCayleyCycle_n_sub`,
  `Papers.arxiv_math_0512416.parabCayleyCycle_cycleToHyperreal`.
- `Papers.arxiv_math_0512416.infCycle_parabCayleyCycle_properties`,
  `Papers.arxiv_math_0512416.infCycle_parabCayleyCycle_fOrthogonal_iff`,
  `Papers.arxiv_math_0512416.parabCayleyCycle_generic_not_preserve_fOrthogonal`.

## Source correspondence

- `parabolic1.tex`, §8.3 (Section 8.3, lines 4406–4492: Lemma 8.5,
  Corollary 8.1, and Lemma 8.6).

## Formalization notes

Verified counterexamples for §8.3 discrepancies: `errata_lemma8_7eh_elliptic_zero_det`,
`errata_lemma8_7p_counterexample`, and `errata_cor8_8_1_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Cayley Transform Extensions on Cycles (§8.3, Lemma 8.5 & Corollary 8.1) -/

section CayleyCycleExtensions

/-- Boundary unit cycle `⟨1, 0, 0, σ⟩` (`u² - σ v² + σ = 0`) for `σ ∈ {-1, 1}`. -/
def unitBoundaryCycle (σ : ℝ) : CycleCoeffs ℝ := ⟨1, 0, 0, σ⟩
theorem unitBoundaryCycle_def (σ : ℝ) : unitBoundaryCycle σ = ⟨1, 0, 0, σ⟩ := by rfl

/-- Reflection cycle `Ĉ = ⟨1, 0, sign, σ⟩` implementing Cayley transforms on cycles. -/
def cayleyCycleHat (σ sign : ℝ) : CycleCoeffs ℝ := ⟨1, 0, sign, σ⟩
theorem cayleyCycleHat_def (σ sign : ℝ) : cayleyCycleHat σ sign = ⟨1, 0, sign, σ⟩ := by rfl

/-- Linear extension of the elliptic/hyperbolic Cayley transform (`σ² = 1`) to
`CycleCoeffs R` (Lemma 8.5(e,h), `parabolic1.tex:4411`). -/
def cayleyCycle {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R) : CycleCoeffs R :=
  ⟨c.k - 2 * σ * c.n - σ * c.m, 2 * c.l, σ * c.k + c.m, c.m - σ * c.k - 2 * c.n⟩
theorem cayleyCycle_def {R : Type*} [CommRing R] (σ : R) (c : CycleCoeffs R) : cayleyCycle σ c =
    ⟨c.k - 2 * σ * c.n - σ * c.m, 2 * c.l, σ * c.k + c.m, c.m - σ * c.k - 2 * c.n⟩ := by rfl

/-- Double-reflection factorization and exact point-cycle covariance for `cayleyCycle`
(Lemma 8.5(e,h), `parabolic1.tex:4411`). -/
theorem cayleyCycle_properties {σ : ℝ} (hσ : σ ^ 2 = 1) (c : CycleCoeffs ℝ) (p : ℝ × ℝ) :
    fscMatrix σ 1 (cayleyCycleHat σ (-1)) * fscMatrix σ 1 (unitBoundaryCycle σ) =
      σ • cayleyMat σ ∧ cycleDet σ 1 (unitBoundaryCycle σ) = -σ ∧
    cycleDet σ 1 (cayleyCycleHat σ (-1)) = -2 * σ ∧
    cycleConjCoeffs σ (-σ) 1 (cayleyCycleHat σ (-1))
        (cycleConjCoeffs σ (-σ) 1 (unitBoundaryCycle σ) c) = cayleyCycle σ c ∧
    ((p.2 + 1) ^ 2 - σ * p.1 ^ 2 ≠ 0 →
      ((p.2 + 1) ^ 2 - σ * p.1 ^ 2) * cycleQuadric σ (cayleyCycle σ c) (cayleyAct σ p) =
        4 * cycleQuadric σ c p ∧
      (cycleQuadric σ (cayleyCycle σ c) (cayleyAct σ p) = 0 ↔ cycleQuadric σ c p = 0)) := by
  refine ⟨Matrix.ext fun i j => ?_, by simp [cycleDet_def, unitBoundaryCycle_def],
    by simp [cycleDet_def, cayleyCycleHat_def]; ring, ?_, fun hD => ?_⟩
  · fin_cases i <;> fin_cases j <;> (rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      (apply ephClifford_ext <;> simp [fscMatrix_def, cayleyCycleHat_def, unitBoundaryCycle_def,
        cayleyMat_def, Matrix.mul_apply, Fin.sum_univ_two]))
  · rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      ((ext <;> simp only [cayleyCycle_def, cayleyCycleHat_def, unitBoundaryCycle_def,
        cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n, cycleConjCoeffs_m]) <;> ring)
  · have hcov : ((p.2 + 1) ^ 2 - σ * p.1 ^ 2) *
        cycleQuadric σ (cayleyCycle σ c) (cayleyAct σ p) = 4 * cycleQuadric σ c p := by
      rw [(cayleyAct_properties hσ).1 p, cycleQuadric_def, cycleQuadric_def, cayleyCycle_def]
      dsimp; set D := (p.2 + 1) ^ 2 - σ * p.1 ^ 2; field_simp [hD]; dsimp [D]
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
    exact ⟨hcov, ⟨fun h0 => by rw [h0, mul_zero] at hcov; linarith,
      fun h0 => by rw [h0, mul_zero] at hcov; exact (mul_eq_zero.mp hcov).resolve_left hD⟩⟩

/-- Counterexample showing `[[± ĕ₁, 1], [1, ∓ ĕ₁]]` (`m = 1`) squares to `0` at `σ_c = -1`. -/
theorem errata_lemma8_7eh_elliptic_zero_det {sign : ℝ} (hsign : sign ^ 2 = 1) :
    let c_pr : CycleCoeffs ℝ := ⟨1, 0, sign, 1⟩
    cycleDet (-1) 1 c_pr = 0 ∧ fscMatrix (-1) 1 c_pr * fscMatrix (-1) 1 c_pr = 0 := by
  intro c_pr; refine ⟨by simp [cycleDet_def, c_pr]; linarith, Matrix.ext fun i j => ?_⟩
  (fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;>
    simp [fscMatrix_def, c_pr, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]) <;>
    linear_combination -hsign

/-- Linear extension `(k, l, n, m) ↦ (k - 2 σ_c n, l, n, m - 2 n)` of `P_{σ_c}` to cycles
(Lemma 8.5(p), `parabolic1.tex:4424`). -/
def parabCayleyCycle {R : Type*} [CommRing R] (σ_c : R) (c : CycleCoeffs R) : CycleCoeffs R :=
  ⟨c.k - 2 * σ_c * c.n, c.l, c.n, c.m - 2 * c.n⟩
theorem parabCayleyCycle_def {R : Type*} [CommRing R] (σ_c : R) (c : CycleCoeffs R) :
    parabCayleyCycle σ_c c = ⟨c.k - 2 * σ_c * c.n, c.l, c.n, c.m - 2 * c.n⟩ := by rfl

/-- `R`-linear equivalence induced by `parabCayleyCycle σ_c` on `CycleCoeffs R`. -/
def parabCayleyCycleLinearEquiv {R : Type*} [CommRing R] (σ_c : R) :
    CycleCoeffs R ≃ₗ[R] CycleCoeffs R where
  toFun := parabCayleyCycle σ_c
  invFun c := ⟨c.k + 2 * σ_c * c.n, c.l, c.n, c.m + 2 * c.n⟩
  left_inv c := by ext <;> simp [parabCayleyCycle_def]
  right_inv c := by ext <;> simp [parabCayleyCycle_def]
  map_add' c d := by ext <;> simp [parabCayleyCycle_def] <;> ring
  map_smul' r c := by ext <;> simp [parabCayleyCycle_def] <;> ring

/-- Exact quadric covariance and non-preservation of zero-`p`-determinant cycles (Lemma 8.5(p),
`parabolic1.tex:4424`). -/
theorem parabCayleyCycle_properties (σ_c : ℝ) (c : CycleCoeffs ℝ) (p : ℝ × ℝ) :
    cycleQuadric 0 (parabCayleyCycle σ_c c) (parabCayleyAct σ_c p) = cycleQuadric 0 c p ∧
    cycleDet 0 1 (zeroRadiusCycle (0 : ℝ) (0, 1)) = 0 ∧
    (σ_c ≠ 1 / 2 → cycleDet 0 1 (parabCayleyCycle σ_c (zeroRadiusCycle (0 : ℝ) (0, 1))) ≠ 0) := by
  refine ⟨by rw [parabCayleyAct_apply, cycleQuadric_def, cycleQuadric_def, parabCayleyCycle_def]
             ring, by simp [cycleDet_def], fun hσc h0 => hσc ?_⟩
  simp [cycleDet_def, parabCayleyCycle_def] at h0; linarith

/-- Counterexample showing `(k - 2 σ_c n, l, n, m + 2 σ_c n)` fails on `v = 2` (`σ_c = 0, 1`). -/
theorem errata_lemma8_7p_counterexample :
    let c : CycleCoeffs ℝ := ⟨0, 0, 1, 4⟩
    let prCycle : ℝ → CycleCoeffs ℝ :=
      fun σ_c => ⟨c.k - 2 * σ_c * c.n, c.l, c.n, c.m + 2 * σ_c * c.n⟩
    cycleQuadric 0 c (0, 2) = 0 ∧ cycleQuadric 0 (prCycle 0) (parabCayleyAct 0 (0, 2)) ≠ 0 ∧
    cycleQuadric 0 (prCycle 1) (parabCayleyAct 1 (0, 2)) ≠ 0 := by
  simp [cycleQuadric_def]; norm_num

/-- Line cycle `⟨0, s, -1, 0⟩` (`v = s u`) containing the `A`-orbit ray through `(1, s)`. -/
def aOrbitLineCycle (s : ℝ) : CycleCoeffs ℝ := ⟨0, s, -1, 0⟩
theorem aOrbitLineCycle_def (s : ℝ) : aOrbitLineCycle s = ⟨0, s, -1, 0⟩ := by rfl

/-- `A`-orbit parabola geometry under `P_e` (`σ_c = -1`) and `P_h` (`σ_c = 1`) (Corollary 8.1(1),
`parabolic1.tex:4462`). -/
theorem parabCayley_aOrbits_properties {σ_c : ℝ} (hσc : σ_c ^ 2 = 1) (s : ℝ) :
    let c' := parabCayleyCycle σ_c (aOrbitLineCycle s)
    cycleQuadric 0 c' (0, -1) = 0 ∧ |focalLength c'| = 1 / 4 ∧ |2 * focalLength c'| = 1 / 2 ∧
    cycleFocus 0 c' = (σ_c * s / 2, σ_c * (σ_c * s / 2) ^ 2 - 1) ∧
    parabCayleyAct (-σ_c) ((cycleFocus 0 c').1, 0) = cycleFocus 0 c' := by
  intro c'
  have hfl : focalLength c' = -σ_c / 4 := by
    rw [focalLength_def]; dsimp [c']; rw [parabCayleyCycle_def, aOrbitLineCycle_def]
    rcases sq_eq_one_iff.mp hσc with rfl | rfl <;> norm_num
  have hvtx : cycleFocus 0 c' = (σ_c * s / 2, σ_c * (σ_c * s / 2) ^ 2 - 1) := by
    rw [cycleFocus_def]; dsimp [c']; rw [parabCayleyCycle_def, aOrbitLineCycle_def]
    rcases sq_eq_one_iff.mp hσc with rfl | rfl <;>
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  exact ⟨by dsimp [c']; rw [cycleQuadric_def, parabCayleyCycle_def, aOrbitLineCycle_def]; ring,
    by rw [hfl]; rcases sq_eq_one_iff.mp hσc with rfl | rfl <;> norm_num,
    by rw [hfl]; rcases sq_eq_one_iff.mp hσc with rfl | rfl <;> norm_num, hvtx,
    by rw [hvtx, parabCayleyAct_apply]; exact Prod.ext rfl (by dsimp; ring)⟩

private lemma kOrbitCycle_eq_tuple (σ t : ℝ) : kOrbitCycle σ t = ⟨1, 0, (t⁻¹ - σ * t) / 2, 1⟩ :=
  rfl

/-- `K`-orbit parabola focal-length bounds under `P_e` (`σ_c = -1`) and `P_h` (`σ_c = 1`)
(Corollary 8.1(2), `parabolic1.tex:4468`). -/
theorem parabCayley_kOrbits_focalLength {t : ℝ} (ht : 0 < t) :
    let c_e := parabCayleyCycle (-1) (kOrbitCycle 0 t)
    let c_h := parabCayleyCycle 1 (kOrbitCycle 0 t)
    c_e.k ≠ 0 ∧ focalLength c_e = 1 / (4 * (t + 1)) ∧ focalLength c_e < 1 / 4 ∧
    2 * focalLength c_e = 1 / (2 * (t + 1)) ∧ 2 * focalLength c_e < 1 / 2 ∧
    (t ≠ 1 → c_h.k ≠ 0 ∧ (focalLength c_h)⁻¹ = 4 * (t - 1) ∧ -4 < (focalLength c_h)⁻¹ ∧
      (2 * focalLength c_h)⁻¹ = 2 * (t - 1) ∧ -2 < (2 * focalLength c_h)⁻¹) := by
  intro c_e c_h; have ht0 : t ≠ 0 := ht.ne'; have ht1_pos : t + 1 ≠ 0 := by linarith
  have hkn : ∀ σ_c : ℝ, (parabCayleyCycle σ_c (kOrbitCycle 0 t)).k = (t - σ_c) / t ∧
      (parabCayleyCycle σ_c (kOrbitCycle 0 t)).n = 1 / (2 * t) := fun σ_c => by
    rw [kOrbitCycle_eq_tuple, parabCayleyCycle_def]
    exact ⟨by dsimp; field_simp [ht0]; ring, by dsimp; field_simp [ht0]; ring⟩
  have hke : c_e.k = (t + 1) / t := (hkn (-1)).1.trans (by ring)
  have hfle : focalLength c_e = 1 / (4 * (t + 1)) := by
    rw [focalLength_def, hke, (hkn (-1)).2]; field_simp [ht0, ht1_pos]; ring
  have h2fle : 2 * focalLength c_e = 1 / (2 * (t + 1)) := by rw [hfle]; field_simp [ht1_pos]; ring
  refine ⟨by rw [hke]; exact div_ne_zero ht1_pos ht0, hfle,
    by rw [hfle]; exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith), h2fle,
    by rw [h2fle]; exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith),
    fun ht1 => ?_⟩
  have hflh : (focalLength c_h)⁻¹ = 4 * (t - 1) := by
    rw [focalLength_def, (hkn 1).1, (hkn 1).2, inv_div]; field_simp [ht0]; ring
  exact ⟨by rw [(hkn 1).1]; exact div_ne_zero (sub_ne_zero.mpr ht1) ht0, hflh,
    by rw [hflh]; linarith, by rw [mul_inv, hflh]; ring, by rw [mul_inv, hflh]; linarith⟩

/-- Counterexample for factor-of-2 discrepancies in `A`- and `K`-orbit parabolic Cayley geometry. -/
theorem errata_cor8_8_1_counterexample :
    let c' := parabCayleyCycle (-1) (aOrbitLineCycle 2)
    cycleQuadric 0 c' (0, -1 / 2) ≠ 0 ∧ |focalLength c'| ≠ 1 / 2 ∧
    (cycleFocus 0 c').2 ≠ (-((cycleFocus 0 c').1) ^ 2 - 1) / 2 ∧
    (focalLength (parabCayleyCycle 1 (kOrbitCycle 0 (1 / 4))))⁻¹ = -3 := by
  intro c'; refine ⟨by dsimp [c']; simp [cycleQuadric_def, parabCayleyCycle_def,
      aOrbitLineCycle_def]; norm_num,
    by rw [(parabCayley_aOrbits_properties (by norm_num) 2).2.1]; norm_num,
    by rw [(parabCayley_aOrbits_properties (by norm_num) 2).2.2.2.1]; norm_num, ?_⟩
  rw [((parabCayley_kOrbits_focalLength (by norm_num : (0 : ℝ) < 1 / 4)).2.2.2.2.2
    (by norm_num)).2.1]; norm_num

end CayleyCycleExtensions

/-! ### 2. Infinitesimal-Radius Cycles under the Parabolic Cayley Transform (§8.3, Lemma 8.6) -/

open scoped Hyperreal

noncomputable section

private lemma coe_pow (r : ℝ) (k : ℕ) : ((r ^ k : ℝ) : ℝ*) = (r : ℝ*) ^ k :=
  map_pow Hyperreal.coeRingHom r k

private lemma epsilon_pow_pos (k : ℕ) : 0 < Hyperreal.epsilon ^ k :=
  pow_pos Hyperreal.epsilon_pos k

private lemma isBigOEps_div_epsilon_pow {k m : ℕ} {x : ℝ*} (hx : IsBigOEps (k + m) x) :
    IsBigOEps k (x / Hyperreal.epsilon ^ m) := by
  rw [isBigOEps_def] at hx ⊢
  obtain ⟨C, hC, hle⟩ := hx
  refine ⟨C, hC, ?_⟩
  rw [abs_div, abs_of_pos (epsilon_pow_pos m), div_le_iff₀ (epsilon_pow_pos m), mul_assoc,
    ← pow_add]
  exact hle

/-- Exact `σ_c`-determinant identity for the parabolic Cayley extension `parabCayleyCycle`. -/
theorem cycleDet_parabCayleyCycle {R : Type*} [CommRing R] (σ_c : R) (c : CycleCoeffs R) :
    cycleDet σ_c 1 (parabCayleyCycle σ_c c) =
      cycleDet σ_c 1 c + 2 * c.n * (c.k + σ_c * c.m - 2 * σ_c * c.n) := by
  simp only [cycleDet_def, parabCayleyCycle_def]
  ring

/-- Exact difference between the `n`-entry of `cycleConjCoeffs σ_c 1 1` after and before
`parabCayleyCycle σ_c`, showing the discrepancy is `-2 c₁.n² (c₂.k + σ_c c₂.m - 2 σ_c c₂.n)`. -/
theorem cycleConjCoeffs_parabCayleyCycle_n_sub {R : Type*} [CommRing R] (σ_c : R)
    (c₁ c₂ : CycleCoeffs R) :
    (cycleConjCoeffs σ_c 1 1 (parabCayleyCycle σ_c c₁) (parabCayleyCycle σ_c c₂)).n -
        (cycleConjCoeffs σ_c 1 1 c₁ c₂).n =
      -2 * c₁.n ^ 2 * (c₂.k + σ_c * c₂.m - 2 * σ_c * c₂.n) := by
  simp only [cycleConjCoeffs_n, parabCayleyCycle_def]
  ring

/-- Compatibility of `parabCayleyCycle` with `cycleToHyperreal`. -/
@[simp]
theorem parabCayleyCycle_cycleToHyperreal (σ_c : ℝ) (d : CycleCoeffs ℝ) :
    parabCayleyCycle (σ_c : ℝ*) (cycleToHyperreal d) =
      cycleToHyperreal (parabCayleyCycle σ_c d) := by
  ext <;> simp [parabCayleyCycle_def, cycleToHyperreal_def]

/-- Preservation of infinitesimal-radius cycles and `σ_r`-focus covariance up to `O(ε²)` under
`parabCayleyCycle`. -/
theorem infCycle_parabCayleyCycle_properties (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let c := infCycle σ_c σ_r (u₀, v₀)
    let c' := parabCayleyCycle (σ_c : ℝ*) c
    IsBigOEps 2 (cycleDet (σ_c : ℝ*) 1 c') ∧
      IsInfinitesimalRadiusCycle (σ_c : ℝ*) 1 c' ∧
      (1 + σ_c * u₀ ^ 2 - v₀ ≠ 0 → IsSameOrderEps 2 (cycleDet (σ_c : ℝ*) 1 c')) ∧
      IsBigOEps 2 ((cycleFocus (σ_r : ℝ*) c').1 - (parabCayleyAct σ_c (u₀, v₀)).1) ∧
      IsBigOEps 2 ((cycleFocus (σ_r : ℝ*) c').2 - (parabCayleyAct σ_c (u₀, v₀)).2) := by
  intro c c'
  obtain ⟨_, _, _, hn_pos, hn_err, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  obtain ⟨_, hdet_c, _, _, _, _, _⟩ := infCycle_properties σ_c σ_r u₀ hv₀
  set n := infCycleN σ_c σ_r v₀
  have hn_O2 : IsBigOEps 2 n := hn_same.isBigOEps
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hdet_eq : cycleDet (σ_c : ℝ*) 1 c' = -Hyperreal.epsilon ^ 2 +
      ((2 * (1 + σ_c * u₀ ^ 2) : ℝ) : ℝ*) * n +
      ((4 * σ_c * (v₀ - 1) : ℝ) : ℝ*) * (n * n) -
      ((2 * σ_c * σ_r : ℝ) : ℝ*) * (n * (n * n)) := by
    dsimp only [c']
    rw [cycleDet_parabCayleyCycle, hdet_c]
    simp only [c, infCycle_k, infCycle_n, infCycle_m]
    dsimp only [n]
    push_cast [coe_pow]
    ring
  have hdet_O2 : IsBigOEps 2 (cycleDet (σ_c : ℝ*) 1 c') := by
    rw [hdet_eq]
    have h1 := (isBigOEps_epsilon_pow 2).neg
    have h2 := hn_O2.coe_mul (2 * (1 + σ_c * u₀ ^ 2))
    have h3 := ((hn_O2.mul hn_O2).mono (by omega : 2 ≤ 2 + 2)).coe_mul (4 * σ_c * (v₀ - 1))
    have h4 := (((hn_O2.mul (hn_O2.mul hn_O2)).mono (by omega : 2 ≤ 2 + (2 + 2))).coe_mul
      (2 * σ_c * σ_r))
    exact ((h1.add h2).add h3).sub h4
  have hk'_diff : IsBigOEps 2 (c'.k - (1 : ℝ*)) := by
    have heq : c'.k - (1 : ℝ*) = ((-2 * σ_c : ℝ) : ℝ*) * n := by
      simp only [c', parabCayleyCycle_def, c, infCycle_k, infCycle_n]
      dsimp only [n]
      push_cast
      ring
    rw [heq]
    exact hn_O2.coe_mul _
  obtain ⟨hk'_ge, hk'_ne⟩ := abs_ge_half_of_sub_isInfinitesimal one_ne_zero
    (hk'_diff.isInfinitesimal (by omega))
  rw [abs_one] at hk'_ge
  refine ⟨hdet_O2, by rw [isInfinitesimalRadiusCycle_def]; exact hdet_O2.isInfinitesimal (by omega),
    fun hne => ?_, ?_, ?_⟩
  · have hsub : cycleDet (σ_c : ℝ*) 1 c' -
        (((1 + σ_c * u₀ ^ 2 - v₀) / v₀ : ℝ) : ℝ*) * Hyperreal.epsilon ^ 2 =
        ((2 * (1 + σ_c * u₀ ^ 2) : ℝ) : ℝ*) * (n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) +
        ((4 * σ_c * (v₀ - 1) : ℝ) : ℝ*) * (n * n) -
        ((2 * σ_c * σ_r : ℝ) : ℝ*) * (n * (n * n)) := by
      rw [hdet_eq]
      push_cast
      field_simp [Hyperreal.coe_ne_zero.mpr hv₀.ne']
      ring
    refine isSameOrderEps_of_sub_isBigOEps (m := 4) (by omega)
      (div_ne_zero hne hv₀.ne') ?_
    rw [hsub]
    have ht1 := hn_err.coe_mul (2 * (1 + σ_c * u₀ ^ 2))
    have ht2 := (hn_O2.mul hn_O2).coe_mul (4 * σ_c * (v₀ - 1))
    have ht3 := ((hn_O2.mul (hn_O2.mul hn_O2)).mono (by omega : 4 ≤ 2 + (2 + 2))).coe_mul
      (2 * σ_c * σ_r)
    exact (ht1.add ht2).sub ht3
  · have hfst : (cycleFocus (σ_r : ℝ*) c').1 - ((parabCayleyAct σ_c (u₀, v₀)).1 : ℝ*) =
        ((2 * u₀ * σ_c : ℝ) : ℝ*) * (n / c'.k) := by
      rw [cycleFocus_fst, parabCayleyAct_apply]
      have hk'_eq : c'.k = 1 - 2 * (σ_c : ℝ*) * n := by
        simp only [c', parabCayleyCycle_def, c, infCycle_k, infCycle_n]; rfl
      have hl'_eq : c'.l = (u₀ : ℝ*) := by
        simp only [c', parabCayleyCycle_def, c, infCycle_l]
      dsimp only
      rw [hl'_eq]
      field_simp [hk'_ne]
      rw [hk'_eq]
      push_cast
      ring
    rw [hfst]
    exact (hn_O2.div_of_abs_ge (by norm_num) hk'_ge).coe_mul _
  · set v₀' : ℝ := v₀ - 1 - σ_c * u₀ ^ 2
    have hv₀'_eq : (parabCayleyAct σ_c (u₀, v₀)).2 = v₀' := by
      rw [parabCayleyAct_apply]
    have hk'_eq : c'.k = 1 - 2 * (σ_c : ℝ*) * n := by
      simp only [c', parabCayleyCycle_def, c, infCycle_k, infCycle_n]; rfl
    have hnum_eq : c'.m * c'.k - c'.l ^ 2 + (σ_r : ℝ*) * c'.n ^ 2 =
        2 * n * ((v₀' : ℝ*) + ((2 * σ_c * (1 - v₀) : ℝ) : ℝ*) * n +
          ((σ_c * σ_r : ℝ) : ℝ*) * (n * n)) := by
      simp only [c', parabCayleyCycle_def, c, infCycle_k, infCycle_l, infCycle_n, infCycle_m]
      dsimp only [n, v₀']
      push_cast [coe_pow]
      ring
    have hsnd : (cycleFocus (σ_r : ℝ*) c').2 - ((parabCayleyAct σ_c (u₀, v₀)).2 : ℝ*) =
        (((2 * σ_c * (1 - v₀ + v₀') : ℝ) : ℝ*) * n +
          ((σ_c * σ_r : ℝ) : ℝ*) * (n * n)) / c'.k := by
      rw [cycleFocus_snd, hv₀'_eq, hnum_eq]
      have hc'n : c'.n = n := by simp only [c', parabCayleyCycle_def, c, infCycle_n]; rfl
      rw [hc'n]
      field_simp [hn_ne, hk'_ne]
      rw [hk'_eq]
      push_cast
      ring
    rw [hsnd]
    have htop : IsBigOEps 2 (((2 * σ_c * (1 - v₀ + v₀') : ℝ) : ℝ*) * n +
        ((σ_c * σ_r : ℝ) : ℝ*) * (n * n)) :=
      (hn_O2.coe_mul _).add (((hn_O2.mul hn_O2).mono (by omega : 2 ≤ 2 + 2)).coe_mul _)
    exact htop.div_of_abs_ge (by norm_num) hk'_ge

/-- Focal-orthogonality covariance of infinitesimal-radius cycles under the parabolic Cayley
transform (Lemma 8.6, `parabolic1.tex:4486`): both the `(2 v₀ / ε²)`-rescaled and
`/ c.n`-rescaled focal-orthogonality residuals agree between `(c, c_tilde)` and
`(parabCayleyCycle σ_c c, parabCayleyCycle σ_c c_tilde)` up to `O(ε²)`, so focal orthogonality at
infinitesimal scale is equivalent before and after `parabCayleyCycle` and holds iff the transformed
cycle passes through `parabCayleyAct σ_c (u₀, v₀)`. -/
theorem infCycle_parabCayleyCycle_fOrthogonal_iff (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (d : CycleCoeffs ℝ) :
    let c := infCycle σ_c σ_r (u₀, v₀)
    let c_tilde := cycleToHyperreal d
    let c' := parabCayleyCycle (σ_c : ℝ*) c
    let c_tilde' := parabCayleyCycle (σ_c : ℝ*) c_tilde
    let q_f : ℝ := cycleQuadric 0 d (u₀, v₀)
    IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n -
        (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n) ∧
      IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n - (q_f : ℝ*)) ∧
      IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n -
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n) ∧
      IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n - (q_f : ℝ*)) ∧
      (IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n) ↔
        IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n)) ∧
      (IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n) ↔
        IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n)) ∧
      (IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n) ↔
        cycleQuadric 0 (parabCayleyCycle σ_c d) (parabCayleyAct σ_c (u₀, v₀)) = 0) := by
  intro c c_tilde c' c_tilde' q_f
  obtain ⟨_, _, hquad, hn_pos, _, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  obtain ⟨_, hdet_c, _, _, _, _, _⟩ := infCycle_properties σ_c σ_r u₀ hv₀
  obtain ⟨hinner_O2, _, _, h2_O2, h2_iff⟩ :=
    infCycle_orthogonality_and_fOrthogonality σ_c σ_r u₀ hv₀ d
  set n := infCycleN σ_c σ_r v₀
  set K : ℝ := d.k + σ_c * d.m - 2 * σ_c * d.n
  have hn_O2 : IsBigOEps 2 n := hn_same.isBigOEps
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hc'n : c'.n = n := by simp only [c', parabCayleyCycle_def, c, infCycle_n]; rfl
  have hcn : c.n = n := by simp only [c, infCycle_n]; rfl
  have hsub_n : (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n -
      (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n = ((-2 * K : ℝ) : ℝ*) * (n * n) := by
    dsimp only [c', c_tilde']
    rw [cycleConjCoeffs_parabCayleyCycle_n_sub, hcn]
    simp only [c_tilde, cycleToHyperreal_k, cycleToHyperreal_m, cycleToHyperreal_n, K]
    push_cast
    ring
  have hdiff_scaled : IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
        (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n -
      (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
        (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n) := by
    have heq : (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n -
        (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n =
        ((-4 * v₀ * K : ℝ) : ℝ*) * ((n / Hyperreal.epsilon ^ 2) * n) := by
      rw [← mul_sub, hsub_n]
      push_cast
      field_simp [(epsilon_pow_pos 2).ne']
      ring
    rw [heq]
    have hq0 : IsBigOEps 0 (n / Hyperreal.epsilon ^ 2) :=
      isBigOEps_div_epsilon_pow (k := 0) (m := 2) (by simpa using hn_O2)
    exact ((hq0.mul hn_O2).coe_mul _).mono (by omega)
  have h2'_O2 : IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
      (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n - (q_f : ℝ*)) := by
    have heq : (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n - (q_f : ℝ*) =
        ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
            (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n -
          (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
            (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n) +
        ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n - (q_f : ℝ*)) := by ring
    rw [heq]
    exact hdiff_scaled.add h2_O2
  have hdiff_div : IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n -
      (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n) := by
    rw [hc'n, hcn, ← sub_div, hsub_n, show ((-2 * K : ℝ) : ℝ*) * (n * n) / n =
      ((-2 * K : ℝ) : ℝ*) * n by field_simp [hn_ne]]
    exact hn_O2.coe_mul _
  have hdiv_base_O2 : IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n -
      (q_f : ℝ*)) := by
    have hconj_eq : (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n =
        c_tilde.n * cycleDet (σ_c : ℝ*) 1 c + c.n * cycleInnerRe (σ_c : ℝ*) 1 c c_tilde := by
      rw [cycleConjCoeffs_n, cycleDet_def, cycleInnerRe_eq]; ring
    have heps_n : Hyperreal.epsilon ^ 2 =
        2 * (v₀ : ℝ*) * n - ((σ_r : ℝ*) - (σ_c : ℝ*)) * n ^ 2 := by
      linear_combination hquad
    have hq_rel : (q_f : ℝ*) =
        ((cycleQuadric (0 : ℝ) d (u₀, 0) : ℝ) : ℝ*) - 2 * (d.n : ℝ*) * (v₀ : ℝ*) := by
      dsimp only [q_f]; rw [cycleQuadric_def, cycleQuadric_def]; push_cast; ring
    have heq : (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n - (q_f : ℝ*) =
        (cycleInnerRe (σ_c : ℝ*) 1 c c_tilde - ((cycleQuadric (0 : ℝ) d (u₀, 0) : ℝ) : ℝ*)) +
        ((d.n * (σ_r - σ_c) : ℝ) : ℝ*) * n := by
      rw [hconj_eq, hdet_c, hcn, heps_n, hq_rel]
      simp only [c_tilde, cycleToHyperreal_n]
      push_cast
      field_simp [hn_ne]
      ring
    rw [heq]
    exact hinner_O2.add (hn_O2.coe_mul _)
  have hdiv'_O2 : IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n -
      (q_f : ℝ*)) := by
    have heq : (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n - (q_f : ℝ*) =
        ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n -
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n) +
        ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n - (q_f : ℝ*)) := by ring
    rw [heq]
    exact hdiff_div.add hdiv_base_O2
  have hiff_std : ∀ X : ℝ*, IsBigOEps 2 (X - (q_f : ℝ*)) →
      (IsInfinitesimal X ↔ q_f = 0) := fun X hX => by
    have hinf := hX.isInfinitesimal (by omega)
    refine ⟨fun h => isInfinitesimal_coe_iff.mp (by simpa using h.sub hinf),
      fun hq => by rw [hq, Hyperreal.coe_zero, sub_zero] at hinf; exact hinf⟩
  have hiff1 : IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
        (cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n) ↔
      IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
        (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n) := by
    rw [hiff_std _ h2'_O2, h2_iff]
  have hiff2 : IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c' c_tilde').n / c'.n) ↔
      IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_tilde).n / c.n) := by
    rw [hiff_std _ hdiv'_O2, hiff_std _ hdiv_base_O2]
  have hcov := (parabCayleyCycle_properties σ_c d (u₀, v₀)).1
  exact ⟨hdiff_scaled, h2'_O2, hdiff_div, hdiv'_O2, hiff1, hiff2,
    hiff1.trans (h2_iff.trans (by rw [hcov]))⟩

/-- Counterexamples showing that `parabCayleyCycle σ_c` does not preserve focal orthogonality for
generic (non-infinitesimal) cycles in `σ_c = -1`, `σ_c = 1`, or `σ_c = 0`. -/
theorem parabCayleyCycle_generic_not_preserve_fOrthogonal :
    let c₁ : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    (let c₂_ell : CycleCoeffs ℝ := ⟨1, 0, 1, 1⟩
     IsFocalOrthogonal (-1 : ℝ) 1 1 c₁ c₂_ell ∧
       ¬ IsFocalOrthogonal (-1 : ℝ) 1 1
         (parabCayleyCycle (-1 : ℝ) c₁) (parabCayleyCycle (-1 : ℝ) c₂_ell)) ∧
    (let c₂_hyp : CycleCoeffs ℝ := ⟨1, 0, 1, -1⟩
     IsFocalOrthogonal (1 : ℝ) 1 1 c₁ c₂_hyp ∧
       ¬ IsFocalOrthogonal (1 : ℝ) 1 1
         (parabCayleyCycle (1 : ℝ) c₁) (parabCayleyCycle (1 : ℝ) c₂_hyp)) ∧
    (let c₂_par : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
     (cycleConjCoeffs (0 : ℝ) 1 1 c₁ c₂_par).n = 0 ∧
       (cycleConjCoeffs (0 : ℝ) 1 1
         (parabCayleyCycle (0 : ℝ) c₁) (parabCayleyCycle (0 : ℝ) c₂_par)).n ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [isFocalOrthogonal_def, isSelfAdjointCycle_def]; norm_num
  · simp [isFocalOrthogonal_def, isSelfAdjointCycle_def, parabCayleyCycle_def]; norm_num
  · simp [isFocalOrthogonal_def, isSelfAdjointCycle_def]; norm_num
  · simp [isFocalOrthogonal_def, isSelfAdjointCycle_def, parabCayleyCycle_def]; norm_num
  · simp
  · simp [parabCayleyCycle_def]

end

end Papers.arxiv_math_0512416
