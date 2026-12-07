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

public import Mathlib.Analysis.Real.Hyperreal
public import Papers.arxiv_math_0512416.MetricsConformality

/-!
# Invariants of Infinitesimal Scale and Infinitesimal Conformality over Hyperreals

This module formalizes §6 of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of
Invariants* (`arXiv:math/0512416`) over genuine Mathlib hyperreals `ℝ*` (`Hyperreal`,
`Hyperreal.epsilon`) under standard Lean axioms:

1. **Hyperreal carrier infrastructure**: canonical embeddings `sl2ToHyperreal`,
   `cycleToHyperreal`, and `pointToHyperreal`, germ-lifted square root `hyperrealSqrt`, and
   non-Archimedean asymptotic predicates `IsInfinitesimal`, `IsBigOEps` (`O(ε^k)`), and
   `IsSameOrderEps` (`Θ(ε^k)`).
2. **Infinitesimal-radius cycles (§6.1)**: `IsInfinitesimalRadiusCycle`, explicit focus-centered
   infinitesimal-radius cycle `infCycle` (`infCycleN`), its `σ_r`-focus, exact squared
   `σ_c`-radius `-ε²`, `Θ(ε²)` focal length and uniqueness of the infinitesimal root, parabolic
   vertical-ray point expansion and exact `-ε²` squared focal length vs non-infinitesimal focal
   length below the focus, `SL(2, ℝ)` and cycle-conjugation order invariance, and infinitesimal
   orthogonality and focal-orthogonality characterizations.
3. **Infinitesimal conformality and dual-number asymptotics (§6.2)**:
   `IsInfinitesimallyConformalFocusAt` and `IsSL2InfinitesimallyConformalFocus`, `O(ε²)` focus
   displacement of `SL(2, ℝ)` in the parabolic space (`σ = 0`) for all `σ_c, σ_r`, non-parabolic
   counterexamples (`σ = ±1`) and sharp `σ = 0` equivalence, direction-independence of the
   infinitesimal-scale focal conformal factor along `infCycle` points, and the `O(ε²)` relation
   between `u + ε v` in `ℝ*` and `DualNumber ℝ`.

## Main declarations

- `Papers.arxiv_math_0512416.hyperrealSqrt`, `Papers.arxiv_math_0512416.IsInfinitesimal`,
  `Papers.arxiv_math_0512416.IsBigOEps`, `Papers.arxiv_math_0512416.IsSameOrderEps`.
- `Papers.arxiv_math_0512416.IsInfinitesimalRadiusCycle`,
  `Papers.arxiv_math_0512416.infCycleN`, `Papers.arxiv_math_0512416.infCycle`,
  `Papers.arxiv_math_0512416.infCycle_properties`,
  `Papers.arxiv_math_0512416.infCycle_other_root_not_infinitesimal`,
  `Papers.arxiv_math_0512416.infCycle_parabolic_points`,
  `Papers.arxiv_math_0512416.below_focus_parabolic_dist_vs_focal_length`,
  `Papers.arxiv_math_0512416.infCycle_sl2_invariance`,
  `Papers.arxiv_math_0512416.cycleConjCoeffs_infinitesimal_invariance`,
  `Papers.arxiv_math_0512416.infCycle_orthogonality_and_fOrthogonality`.
- `Papers.arxiv_math_0512416.IsInfinitesimallyConformalFocusAt`,
  `Papers.arxiv_math_0512416.IsSL2InfinitesimallyConformalFocus`,
  `Papers.arxiv_math_0512416.infinitesimal_conformal_focus_parabolic`,
  `Papers.arxiv_math_0512416.isSL2InfinitesimallyConformalFocus_iff`,
  `Papers.arxiv_math_0512416.infCycle_focal_conformal_factor_limit`,
  `Papers.arxiv_math_0512416.hyperreal_dualNumber_mul_approx`.

## Source correspondence

- `parabolic1.tex`, §6.1 and §6.2.

## Formalization notes

See `README.md#formalization-notes` for the non-parabolic (`σ ≠ 0`) focus-displacement
discrepancy in §6.2 (Proposition 6.1), verified by `errata_prop6_8_nonparabolic_counterexample`.
-/

public section

namespace Papers.arxiv_math_0512416

open scoped Hyperreal

noncomputable section

/-! ### 1. Hyperreal Embeddings, Square Root, and Non-Archimedean Asymptotics -/

section HyperrealAsymptotics

private lemma coe_pow (r : ℝ) (k : ℕ) : ((r ^ k : ℝ) : ℝ*) = (r : ℝ*) ^ k :=
  map_pow Hyperreal.coeRingHom r k

/-- Canonical group embedding `SL(2, ℝ) → SL(2, ℝ*)` induced by `Hyperreal.coeRingHom`. -/
def sl2ToHyperreal (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ* :=
  Matrix.SpecialLinearGroup.map Hyperreal.coeRingHom.toRingHom g

theorem sl2ToHyperreal_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2ToHyperreal g = Matrix.SpecialLinearGroup.map Hyperreal.coeRingHom.toRingHom g := by rfl

@[simp] theorem sl2ToHyperreal_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (i j : Fin 2) :
    (sl2ToHyperreal g).1 i j = (g.1 i j : ℝ*) := by rfl

/-- Coefficientwise embedding of a standard real cycle into `CycleCoeffs ℝ*`. -/
def cycleToHyperreal (c : CycleCoeffs ℝ) : CycleCoeffs ℝ* := ⟨c.k, c.l, c.n, c.m⟩

theorem cycleToHyperreal_def (c : CycleCoeffs ℝ) :
    cycleToHyperreal c = ⟨c.k, c.l, c.n, c.m⟩ := by rfl

@[simp] theorem cycleToHyperreal_k (c : CycleCoeffs ℝ) : (cycleToHyperreal c).k = c.k := by rfl
@[simp] theorem cycleToHyperreal_l (c : CycleCoeffs ℝ) : (cycleToHyperreal c).l = c.l := by rfl
@[simp] theorem cycleToHyperreal_n (c : CycleCoeffs ℝ) : (cycleToHyperreal c).n = c.n := by rfl
@[simp] theorem cycleToHyperreal_m (c : CycleCoeffs ℝ) : (cycleToHyperreal c).m = c.m := by rfl

/-- Coordinatewise embedding of a standard planar point `ℝ × ℝ` into `ℝ* × ℝ*`. -/
def pointToHyperreal (p : ℝ × ℝ) : ℝ* × ℝ* := ((p.1 : ℝ*), (p.2 : ℝ*))

theorem pointToHyperreal_def (p : ℝ × ℝ) : pointToHyperreal p = ((p.1 : ℝ*), (p.2 : ℝ*)) := by rfl

@[simp] theorem pointToHyperreal_fst (p : ℝ × ℝ) : (pointToHyperreal p).1 = p.1 := by rfl
@[simp] theorem pointToHyperreal_snd (p : ℝ × ℝ) : (pointToHyperreal p).2 = p.2 := by rfl

/-- Ultraproduct lift of `Real.sqrt` to the hyperreals `ℝ*` via `Filter.Germ.map`. -/
def hyperrealSqrt (x : ℝ*) : ℝ* := Filter.Germ.map Real.sqrt x

theorem hyperrealSqrt_def (x : ℝ*) : hyperrealSqrt x = Filter.Germ.map Real.sqrt x := by rfl

@[simp] theorem hyperrealSqrt_coe (r : ℝ) : hyperrealSqrt (r : ℝ*) = (Real.sqrt r : ℝ*) := by rfl

/-- Nonnegativity of `hyperrealSqrt` on all hyperreals. -/
theorem hyperrealSqrt_nonneg (x : ℝ*) : 0 ≤ hyperrealSqrt x := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x; rw [hyperrealSqrt_def]
  exact Hyperreal.ofSeq_le_ofSeq.mpr (Filter.Eventually.of_forall fun n => Real.sqrt_nonneg (f n))

/-- Monotonicity of `hyperrealSqrt` on `ℝ*`. -/
theorem hyperrealSqrt_le_hyperrealSqrt {x y : ℝ*} (h : x ≤ y) :
    hyperrealSqrt x ≤ hyperrealSqrt y := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x; obtain ⟨g, rfl⟩ := Hyperreal.ofSeq_surjective y
  rw [hyperrealSqrt_def, hyperrealSqrt_def]
  exact Hyperreal.ofSeq_le_ofSeq.mpr
    ((Hyperreal.ofSeq_le_ofSeq.mp h).mono fun _ hn => Real.sqrt_le_sqrt hn)

/-- Squaring `hyperrealSqrt x` recovers `x` whenever `0 ≤ x`. -/
theorem sq_hyperrealSqrt {x : ℝ*} (hx : 0 ≤ x) : hyperrealSqrt x ^ 2 = x := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x
  have hf := Hyperreal.ofSeq_le_ofSeq.mp hx
  rw [hyperrealSqrt_def]
  change Hyperreal.ofSeq (fun n => Real.sqrt (f n) ^ 2) = Hyperreal.ofSeq f
  exact le_antisymm (Hyperreal.ofSeq_le_ofSeq.mpr (hf.mono fun _ hn => (Real.sq_sqrt hn).le))
    (Hyperreal.ofSeq_le_ofSeq.mpr (hf.mono fun _ hn => (Real.sq_sqrt hn).ge))

/-- Square root of a square of a nonnegative hyperreal. -/
theorem hyperrealSqrt_sq {x : ℝ*} (hx : 0 ≤ x) : hyperrealSqrt (x ^ 2) = x := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x
  have hf := Hyperreal.ofSeq_le_ofSeq.mp hx
  rw [hyperrealSqrt_def]
  change Hyperreal.ofSeq (fun n => Real.sqrt (f n ^ 2)) = Hyperreal.ofSeq f
  exact le_antisymm (Hyperreal.ofSeq_le_ofSeq.mpr (hf.mono fun _ hn => (Real.sqrt_sq hn).le))
    (Hyperreal.ofSeq_le_ofSeq.mpr (hf.mono fun _ hn => (Real.sqrt_sq hn).ge))

/-- Non-Archimedean characterization of `ε`: `0 < n * ε < 1` for every positive `n : ℕ`. -/
theorem nat_mul_epsilon_lt_one (n : ℕ) :
    (n : ℝ*) * Hyperreal.epsilon < 1 ∧ (0 < n → 0 < (n : ℝ*) * Hyperreal.epsilon) := by
  refine ⟨?_, fun hn => mul_pos (by exact_mod_cast hn) Hyperreal.epsilon_pos⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · set nr : ℝ := (n : ℝ)
    have hnr : 0 < nr := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcast : (n : ℝ*) = (nr : ℝ*) := by norm_cast
    rw [hcast]
    calc (nr : ℝ*) * Hyperreal.epsilon < (nr : ℝ*) * ((nr⁻¹ : ℝ) : ℝ*) :=
          mul_lt_mul_of_pos_left (Hyperreal.epsilon_lt_of_pos (inv_pos.mpr hnr))
            (Hyperreal.coe_pos.mpr hnr)
      _ = ((nr * nr⁻¹ : ℝ) : ℝ*) := (Hyperreal.coe_mul nr nr⁻¹).symm
      _ = 1 := by rw [mul_inv_cancel₀ hnr.ne', Hyperreal.coe_one]

/-- A hyperreal `x : ℝ*` is infinitesimal if `|x| < r` for every positive real number `r`. -/
def IsInfinitesimal (x : ℝ*) : Prop := ∀ r : ℝ, 0 < r → |x| < (r : ℝ*)

theorem isInfinitesimal_def (x : ℝ*) :
    IsInfinitesimal x ↔ ∀ r : ℝ, 0 < r → |x| < (r : ℝ*) := by rfl

@[simp] theorem isInfinitesimal_zero : IsInfinitesimal 0 := by
  rw [isInfinitesimal_def]; intro r hr; simpa using Hyperreal.coe_pos.mpr hr

theorem isInfinitesimal_epsilon : IsInfinitesimal Hyperreal.epsilon := by
  rw [isInfinitesimal_def]; intro r hr
  rw [abs_of_pos Hyperreal.epsilon_pos]; exact Hyperreal.epsilon_lt_of_pos hr

theorem IsInfinitesimal.neg {x : ℝ*} (hx : IsInfinitesimal x) : IsInfinitesimal (-x) := by
  rw [isInfinitesimal_def] at hx ⊢; intro r hr; rw [abs_neg]; exact hx r hr

theorem IsInfinitesimal.add {x y : ℝ*} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x + y) := by
  rw [isInfinitesimal_def] at hx hy ⊢; intro r hr
  have h1 := hx (r / 2) (half_pos hr); have h2 := hy (r / 2) (half_pos hr)
  have hsum : (((r / 2 : ℝ) : ℝ*) + ((r / 2 : ℝ) : ℝ*)) = (r : ℝ*) := by
    rw [← Hyperreal.coe_add, add_halves]
  exact (abs_add_le x y).trans_lt (by linarith)

theorem IsInfinitesimal.sub {x y : ℝ*} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsInfinitesimal.mul_of_bdd_left {x y : ℝ*} (hx : ∃ M : ℝ, |x| ≤ (M : ℝ*))
    (hy : IsInfinitesimal y) : IsInfinitesimal (x * y) := by
  obtain ⟨M, hM⟩ := hx; rw [isInfinitesimal_def] at hy ⊢; intro r hr
  set B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hxB : |x| ≤ (B : ℝ*) := hM.trans (Hyperreal.coe_le_coe.mpr (le_max_left M 1))
  calc |x * y| = |x| * |y| := abs_mul x y
    _ ≤ (B : ℝ*) * |y| := mul_le_mul_of_nonneg_right hxB (abs_nonneg y)
    _ < (B : ℝ*) * ((r / B : ℝ) : ℝ*) :=
        mul_lt_mul_of_pos_left (hy (r / B) (div_pos hr hB)) (Hyperreal.coe_pos.mpr hB)
    _ = (r : ℝ*) := by rw [← Hyperreal.coe_mul, mul_div_cancel₀ r hB.ne']

theorem IsInfinitesimal.coe_mul (c : ℝ) {y : ℝ*} (hy : IsInfinitesimal y) :
    IsInfinitesimal ((c : ℝ*) * y) :=
  hy.mul_of_bdd_left ⟨|c|, by rw [Hyperreal.coe_abs]⟩

/-- A nonzero standard real number is not infinitesimal in `ℝ*`. -/
theorem not_isInfinitesimal_coe {r : ℝ} (hr : r ≠ 0) : ¬ IsInfinitesimal (r : ℝ*) := fun h => by
  have hlt := h (|r| / 2) (half_pos (abs_pos.mpr hr))
  rw [← Hyperreal.coe_abs, Hyperreal.coe_lt_coe] at hlt; linarith [abs_pos.mpr hr]

@[simp] theorem isInfinitesimal_coe_iff {r : ℝ} : IsInfinitesimal (r : ℝ*) ↔ r = 0 :=
  ⟨fun h => by_contra fun hr => not_isInfinitesimal_coe hr h, fun hr => by simp [hr]⟩

/-- Any hyperreal infinitesimally close to a nonzero standard real is not infinitesimal. -/
theorem not_isInfinitesimal_of_sub_coe {x : ℝ*} {r : ℝ} (hr : r ≠ 0)
    (h : IsInfinitesimal (x - (r : ℝ*))) : ¬ IsInfinitesimal x := fun hx =>
  not_isInfinitesimal_coe hr (by simpa using hx.sub h)

/-- Lower bound `|d₀| / 2 ≤ |D|` and nonvanishing when `D - d₀` is infinitesimal and `d₀ ≠ 0`. -/
theorem abs_ge_half_of_sub_isInfinitesimal {D : ℝ*} {d₀ : ℝ} (hd₀ : d₀ ≠ 0)
    (h : IsInfinitesimal (D - (d₀ : ℝ*))) : ((|d₀| / 2 : ℝ) : ℝ*) ≤ |D| ∧ D ≠ 0 := by
  have hd_pos : 0 < |d₀| := abs_pos.mpr hd₀
  have hlt := h (|d₀| / 2) (half_pos hd_pos)
  have htri : |(d₀ : ℝ*)| ≤ |D| + |D - (d₀ : ℝ*)| := by
    simpa [abs_sub_comm] using abs_add_le D ((d₀ : ℝ*) - D)
  rw [← Hyperreal.coe_abs] at htri
  have hhalf : ((|d₀| : ℝ) : ℝ*) - ((|d₀| / 2 : ℝ) : ℝ*) = ((|d₀| / 2 : ℝ) : ℝ*) := by
    rw [← Hyperreal.coe_sub, sub_half]
  have hge : ((|d₀| / 2 : ℝ) : ℝ*) ≤ |D| := by linarith
  refine ⟨hge, fun h0 => ?_⟩
  rw [h0, abs_zero] at hge; exact not_lt_of_ge hge (Hyperreal.coe_pos.mpr (half_pos hd_pos))

/-- Asymptotic upper bound `x = O(ε^k)` in `ℝ*`. -/
def IsBigOEps (k : ℕ) (x : ℝ*) : Prop := ∃ C : ℝ, 0 ≤ C ∧ |x| ≤ (C : ℝ*) * Hyperreal.epsilon ^ k

theorem isBigOEps_def (k : ℕ) (x : ℝ*) :
    IsBigOEps k x ↔ ∃ C : ℝ, 0 ≤ C ∧ |x| ≤ (C : ℝ*) * Hyperreal.epsilon ^ k := by rfl

/-- Exact asymptotic order `x = Θ(ε^k)` in `ℝ*`. -/
def IsSameOrderEps (k : ℕ) (x : ℝ*) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    (c₁ : ℝ*) * Hyperreal.epsilon ^ k ≤ |x| ∧ |x| ≤ (c₂ : ℝ*) * Hyperreal.epsilon ^ k

theorem isSameOrderEps_def (k : ℕ) (x : ℝ*) :
    IsSameOrderEps k x ↔ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (c₁ : ℝ*) * Hyperreal.epsilon ^ k ≤ |x| ∧ |x| ≤ (c₂ : ℝ*) * Hyperreal.epsilon ^ k := by rfl

private lemma epsilon_le_one : ε ≤ 1 := (Hyperreal.epsilon_lt_of_pos one_pos).le
private lemma epsilon_pow_pos (k : ℕ) : 0 < ε ^ k := pow_pos Hyperreal.epsilon_pos k

theorem isBigOEps_zero_coe (r : ℝ) : IsBigOEps 0 (r : ℝ*) := by
  rw [isBigOEps_def]; exact ⟨|r|, abs_nonneg r, by simp [Hyperreal.coe_abs]⟩

theorem isBigOEps_epsilon_pow (k : ℕ) : IsBigOEps k (Hyperreal.epsilon ^ k) := by
  rw [isBigOEps_def]; exact ⟨1, zero_le_one, by simp [abs_of_pos (epsilon_pow_pos k)]⟩

theorem isSameOrderEps_epsilon_pow (k : ℕ) : IsSameOrderEps k (Hyperreal.epsilon ^ k) := by
  rw [isSameOrderEps_def]
  exact ⟨1, 1, one_pos, one_pos, by simp [abs_of_pos (epsilon_pow_pos k)],
    by simp [abs_of_pos (epsilon_pow_pos k)]⟩

theorem IsSameOrderEps.isBigOEps {k : ℕ} {x : ℝ*} (h : IsSameOrderEps k x) : IsBigOEps k x := by
  rw [isSameOrderEps_def] at h; obtain ⟨_, c₂, _, hc₂, _, h2⟩ := h
  rw [isBigOEps_def]; exact ⟨c₂, hc₂.le, h2⟩

theorem IsSameOrderEps.neg {k : ℕ} {x : ℝ*} (h : IsSameOrderEps k x) : IsSameOrderEps k (-x) := by
  rw [isSameOrderEps_def] at h ⊢; simpa [abs_neg] using h

theorem IsBigOEps.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : ℝ*} (hx : IsBigOEps k₂ x) :
    IsBigOEps k₁ x := by
  rw [isBigOEps_def] at hx ⊢; obtain ⟨C, hC, hxC⟩ := hx
  exact ⟨C, hC, hxC.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one Hyperreal.epsilon_pos.le epsilon_le_one hk)
    (Hyperreal.coe_nonneg.mpr hC))⟩

theorem IsBigOEps.isInfinitesimal {k : ℕ} (hk : 1 ≤ k) {x : ℝ*} (hx : IsBigOEps k x) :
    IsInfinitesimal x := by
  have hx1 := hx.mono hk; rw [isBigOEps_def] at hx1; obtain ⟨C, hC, hxC⟩ := hx1
  rw [pow_one] at hxC; rw [isInfinitesimal_def]; intro r hr
  have hlt := (isInfinitesimal_epsilon.coe_mul C) r hr
  rw [abs_of_nonneg (mul_nonneg (Hyperreal.coe_nonneg.mpr hC) Hyperreal.epsilon_pos.le)] at hlt
  exact hxC.trans_lt hlt

theorem IsBigOEps.neg {k : ℕ} {x : ℝ*} (hx : IsBigOEps k x) : IsBigOEps k (-x) := by
  rw [isBigOEps_def] at hx ⊢; simpa [abs_neg] using hx

theorem IsBigOEps.add {k : ℕ} {x y : ℝ*} (hx : IsBigOEps k x) (hy : IsBigOEps k y) :
    IsBigOEps k (x + y) := by
  rw [isBigOEps_def] at hx hy ⊢; obtain ⟨C₁, hC₁, h1⟩ := hx; obtain ⟨C₂, hC₂, h2⟩ := hy
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, (abs_add_le x y).trans ?_⟩
  rw [Hyperreal.coe_add, right_distrib]; exact add_le_add h1 h2

theorem IsBigOEps.sub {k : ℕ} {x y : ℝ*} (hx : IsBigOEps k x) (hy : IsBigOEps k y) :
    IsBigOEps k (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsBigOEps.mul {k₁ k₂ : ℕ} {x y : ℝ*} (hx : IsBigOEps k₁ x) (hy : IsBigOEps k₂ y) :
    IsBigOEps (k₁ + k₂) (x * y) := by
  rw [isBigOEps_def] at hx hy ⊢; obtain ⟨C₁, hC₁, h1⟩ := hx; obtain ⟨C₂, hC₂, h2⟩ := hy
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  rw [abs_mul, Hyperreal.coe_mul, pow_add]
  exact (mul_le_mul h1 h2 (abs_nonneg y)
    (mul_nonneg (Hyperreal.coe_nonneg.mpr hC₁) (epsilon_pow_pos k₁).le)).trans_eq (by ring)

theorem IsBigOEps.coe_mul (c : ℝ) {k : ℕ} {x : ℝ*} (hx : IsBigOEps k x) :
    IsBigOEps k ((c : ℝ*) * x) := by simpa using (isBigOEps_zero_coe c).mul hx

theorem IsBigOEps.div_of_abs_ge {k : ℕ} {x D : ℝ*} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hD : (c₀ : ℝ*) ≤ |D|) (hx : IsBigOEps k x) : IsBigOEps k (x / D) := by
  rw [isBigOEps_def] at hx ⊢; obtain ⟨C, hC, hxC⟩ := hx
  have hc₀' : (0 : ℝ*) < (c₀ : ℝ*) := Hyperreal.coe_pos.mpr hc₀
  refine ⟨C / c₀, div_nonneg hC hc₀.le, ?_⟩
  rw [abs_div, div_le_iff₀ (hc₀'.trans_le hD), Hyperreal.coe_div]
  calc |x| ≤ (C : ℝ*) * Hyperreal.epsilon ^ k := hxC
    _ = ((C : ℝ*) / (c₀ : ℝ*) * Hyperreal.epsilon ^ k) * (c₀ : ℝ*) := by field_simp [hc₀'.ne']
    _ ≤ ((C : ℝ*) / (c₀ : ℝ*) * Hyperreal.epsilon ^ k) * |D| :=
        mul_le_mul_of_nonneg_left hD
          (mul_nonneg (div_nonneg (Hyperreal.coe_nonneg.mpr hC) hc₀'.le) (epsilon_pow_pos k).le)

private lemma IsBigOEps.div_epsilon_pow {k m : ℕ} {x : ℝ*} (hx : IsBigOEps (k + m) x) :
    IsBigOEps k (x / Hyperreal.epsilon ^ m) := by
  rw [isBigOEps_def] at hx ⊢; obtain ⟨C, hC, hle⟩ := hx
  refine ⟨C, hC, ?_⟩
  rw [abs_div, abs_of_pos (epsilon_pow_pos m), div_le_iff₀ (epsilon_pow_pos m), mul_assoc,
    ← pow_add]
  exact hle

/-- If `x - r * ε^k = O(ε^m)` with `k + 1 ≤ m` and `r ≠ 0`, then `x` has exact order `Θ(ε^k)`. -/
theorem isSameOrderEps_of_sub_isBigOEps {k m : ℕ} (hm : k + 1 ≤ m) {x : ℝ*} {r : ℝ}
    (hr : r ≠ 0) (h : IsBigOEps m (x - (r : ℝ*) * Hyperreal.epsilon ^ k)) :
    IsSameOrderEps k x := by
  have hm' := h.mono hm; rw [isBigOEps_def] at hm'; obtain ⟨C, hC, hle⟩ := hm'
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hCeps : (C : ℝ*) * Hyperreal.epsilon < ((|r| / 2 : ℝ) : ℝ*) := by
    have hi := (isInfinitesimal_epsilon.coe_mul C) (|r| / 2) (half_pos hr_pos)
    rwa [abs_of_nonneg (mul_nonneg (Hyperreal.coe_nonneg.mpr hC) Hyperreal.epsilon_pos.le)] at hi
  have hdiff : |x - (r : ℝ*) * Hyperreal.epsilon ^ k| ≤
      ((|r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k := by
    calc |x - (r : ℝ*) * Hyperreal.epsilon ^ k| ≤ (C : ℝ*) * Hyperreal.epsilon ^ (k + 1) := hle
      _ = ((C : ℝ*) * Hyperreal.epsilon) * Hyperreal.epsilon ^ k := by rw [pow_succ]; ring
      _ ≤ ((|r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k :=
          mul_le_mul_of_nonneg_right hCeps.le (epsilon_pow_pos k).le
  have hmain : |(r : ℝ*) * Hyperreal.epsilon ^ k| = ((|r| : ℝ) : ℝ*) * Hyperreal.epsilon ^ k := by
    rw [abs_mul, ← Hyperreal.coe_abs, abs_of_pos (epsilon_pow_pos k)]
  have htri1 : |x| ≤ |x - (r : ℝ*) * ε ^ k| + |(r : ℝ*) * ε ^ k| := by
    simpa using abs_add_le (x - (r : ℝ*) * ε ^ k) ((r : ℝ*) * ε ^ k)
  have htri2 : |(r : ℝ*) * ε ^ k| ≤ |x| + |x - (r : ℝ*) * ε ^ k| := by
    simpa [abs_sub_comm] using abs_add_le x ((r : ℝ*) * ε ^ k - x)
  rw [isSameOrderEps_def]
  refine ⟨|r| / 2, 3 * |r| / 2, half_pos hr_pos, by positivity, ?_, ?_⟩
  · have hsub : ((|r| : ℝ) : ℝ*) - ((|r| / 2 : ℝ) : ℝ*) = ((|r| / 2 : ℝ) : ℝ*) := by
      rw [← Hyperreal.coe_sub, sub_half]
    have h1 : ((|r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k = ((|r| : ℝ) : ℝ*) *
        Hyperreal.epsilon ^ k - ((|r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k := by
      rw [← sub_mul, hsub]
    linarith
  · have hadd : ((|r| / 2 : ℝ) : ℝ*) + ((|r| : ℝ) : ℝ*) = ((3 * |r| / 2 : ℝ) : ℝ*) := by
      rw [← Hyperreal.coe_add]; congr 1; ring
    have h2 : ((|r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k + ((|r| : ℝ) : ℝ*) *
        Hyperreal.epsilon ^ k = ((3 * |r| / 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ k := by
      rw [← add_mul, hadd]
    linarith

end HyperrealAsymptotics

/-! ### 2. Infinitesimal-Radius Cycles, Point Asymptotics, and Orthogonality (§6.1) -/

section InfinitesimalRadiusCycles

/-- A cycle over `ℝ*` is an infinitesimal-radius cycle if `cycleDet σ_c s c` is infinitesimal
(Definition 6.1, `parabolic1.tex:3437`). -/
def IsInfinitesimalRadiusCycle (σ_c s : ℝ*) (c : CycleCoeffs ℝ*) : Prop :=
  IsInfinitesimal (cycleDet σ_c s c)

theorem isInfinitesimalRadiusCycle_def (σ_c s : ℝ*) (c : CycleCoeffs ℝ*) :
    IsInfinitesimalRadiusCycle σ_c s c ↔ IsInfinitesimal (cycleDet σ_c s c) := by rfl

/-- Parameter `n` of the canonical infinitesimal-radius cycle with `σ_r`-focus `(u₀, v₀)` and
squared `σ_c`-radius `-ε²` (Eq. (6.2), `parabolic1.tex:3452`). -/
def infCycleN (σ_c σ_r v₀ : ℝ) : ℝ* :=
  if σ_r = σ_c then Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))
  else ((v₀ : ℝ*) -
    hyperrealSqrt ((v₀ : ℝ*) ^ 2 - ((σ_r : ℝ*) - (σ_c : ℝ*)) * Hyperreal.epsilon ^ 2)) /
    ((σ_r : ℝ*) - (σ_c : ℝ*))

theorem infCycleN_def (σ_c σ_r v₀ : ℝ) :
    infCycleN σ_c σ_r v₀ =
      if σ_r = σ_c then Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))
      else ((v₀ : ℝ*) -
        hyperrealSqrt ((v₀ : ℝ*) ^ 2 - ((σ_r : ℝ*) - (σ_c : ℝ*)) * Hyperreal.epsilon ^ 2)) /
        ((σ_r : ℝ*) - (σ_c : ℝ*)) := by rfl

/-- Canonical `k`-normalized infinitesimal-radius cycle `⟨1, u₀, n, u₀² + 2 n v₀ - σ_r n²⟩`
(Definition 6.1, Eq. (6.1), `parabolic1.tex:3437,3446`). -/
def infCycle (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) : CycleCoeffs ℝ* :=
  let n := infCycleN σ_c σ_r p₀.2
  ⟨1, p₀.1, n, (p₀.1 : ℝ*) ^ 2 + 2 * n * p₀.2 - σ_r * n ^ 2⟩

theorem infCycle_def (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) :
    infCycle σ_c σ_r p₀ =
      let n := infCycleN σ_c σ_r p₀.2
      ⟨1, p₀.1, n, (p₀.1 : ℝ*) ^ 2 + 2 * n * p₀.2 - σ_r * n ^ 2⟩ := by rfl

@[simp] theorem infCycle_k (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) : (infCycle σ_c σ_r p₀).k = 1 := by rfl
@[simp] theorem infCycle_l (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) : (infCycle σ_c σ_r p₀).l = p₀.1 := by rfl
@[simp] theorem infCycle_n (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) :
    (infCycle σ_c σ_r p₀).n = infCycleN σ_c σ_r p₀.2 := by rfl
@[simp] theorem infCycle_m (σ_c σ_r : ℝ) (p₀ : ℝ × ℝ) :
    (infCycle σ_c σ_r p₀).m = (p₀.1 : ℝ*) ^ 2 + 2 * infCycleN σ_c σ_r p₀.2 * p₀.2 -
      σ_r * infCycleN σ_c σ_r p₀.2 ^ 2 := by rfl

/-- Radicand positivity, conjugate formula, quadratic equation, and `Θ(ε²)` / `O(ε⁴)` asymptotics
of `infCycleN σ_c σ_r v₀` for `0 < v₀` (Lemma 6.1, Eq. (6.2),
`parabolic1.tex:3442,3452`). -/
theorem infCycleN_asymptotics (σ_c σ_r : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let Δ : ℝ* := (v₀ : ℝ*) ^ 2 - ((σ_r : ℝ*) - (σ_c : ℝ*)) * Hyperreal.epsilon ^ 2
    let n : ℝ* := infCycleN σ_c σ_r v₀
    0 < Δ ∧ n = Hyperreal.epsilon ^ 2 / ((v₀ : ℝ*) + hyperrealSqrt Δ) ∧
      ((σ_r : ℝ*) - (σ_c : ℝ*)) * n ^ 2 - 2 * (v₀ : ℝ*) * n + Hyperreal.epsilon ^ 2 = 0 ∧
      0 < n ∧ IsBigOEps 4 (n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) ∧ IsSameOrderEps 2 n := by
  intro Δ n
  have hv₀' : (0 : ℝ*) < (v₀ : ℝ*) := Hyperreal.coe_pos.mpr hv₀
  have hlt := (((isBigOEps_epsilon_pow 2).coe_mul (σ_r - σ_c)).isInfinitesimal (by omega))
    (3 * v₀ ^ 2 / 4) (by positivity)
  have hsub_le : ((σ_r : ℝ*) - (σ_c : ℝ*)) * ε ^ 2 ≤ ((3 * v₀ ^ 2 / 4 : ℝ) : ℝ*) := by
    rw [← Hyperreal.coe_sub]; exact (le_abs_self _).trans hlt.le
  have hq : (((v₀ / 2 : ℝ) : ℝ*) ^ 2) + ((3 * v₀ ^ 2 / 4 : ℝ) : ℝ*) = (v₀ : ℝ*) ^ 2 := by
    rw [← coe_pow, ← Hyperreal.coe_add, ← coe_pow]; exact Hyperreal.coe_eq_coe.mpr (by ring)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (pow_pos (Hyperreal.coe_pos.mpr (half_pos hv₀)) 2)
    (by dsimp only [Δ]; linarith)
  have hden_ge : (v₀ : ℝ*) ≤ (v₀ : ℝ*) + hyperrealSqrt Δ := by linarith [hyperrealSqrt_nonneg Δ]
  have hden_pos : 0 < (v₀ : ℝ*) + hyperrealSqrt Δ := hv₀'.trans_le hden_ge
  have hS_sq : hyperrealSqrt Δ ^ 2 = Δ := sq_hyperrealSqrt hΔ_pos.le
  have hn_conj : n = Hyperreal.epsilon ^ 2 / ((v₀ : ℝ*) + hyperrealSqrt Δ) := by
    dsimp only [n]; rw [infCycleN_def]; split_ifs with h_eq
    · subst h_eq; have hΔ0 : Δ = (v₀ : ℝ*) ^ 2 := by dsimp only [Δ]; ring
      rw [hΔ0, hyperrealSqrt_sq hv₀'.le, two_mul]
    · have hne : (σ_r : ℝ*) - (σ_c : ℝ*) ≠ 0 := by
        rw [← Hyperreal.coe_sub]; exact Hyperreal.coe_ne_zero.mpr (sub_ne_zero.mpr h_eq)
      rw [div_eq_div_iff hne hden_pos.ne']; dsimp only [Δ] at hS_sq ⊢; linear_combination -hS_sq
  have hn_pos : 0 < n := by rw [hn_conj]; exact div_pos (epsilon_pow_pos 2) hden_pos
  have hquad :
      ((σ_r : ℝ*) - (σ_c : ℝ*)) * n ^ 2 - 2 * (v₀ : ℝ*) * n + Hyperreal.epsilon ^ 2 = 0 := by
    dsimp only [n]; rw [infCycleN_def]; split_ifs with h_eq
    · subst h_eq; field_simp [hv₀'.ne']; ring
    · have hne : (σ_r : ℝ*) - (σ_c : ℝ*) ≠ 0 := by
        rw [← Hyperreal.coe_sub]; exact Hyperreal.coe_ne_zero.mpr (sub_ne_zero.mpr h_eq)
      dsimp only [Δ] at hS_sq; field_simp [hne]; linear_combination hS_sq
  have hn_bigO : IsBigOEps 2 n := by
    rw [hn_conj]; exact (isBigOEps_epsilon_pow 2).div_of_abs_ge hv₀ (by rwa [abs_of_pos hden_pos])
  have hn_err : IsBigOEps 4 (n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) := by
    have hid : n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*)) =
        (((σ_r - σ_c) / (2 * v₀) : ℝ) : ℝ*) * (n * n) := by
      push_cast; field_simp [hv₀'.ne']; linear_combination -hquad
    rw [hid]; exact (hn_bigO.mul hn_bigO).coe_mul _
  have hn_same : IsSameOrderEps 2 n := by
    refine isSameOrderEps_of_sub_isBigOEps (m := 4) (by omega)
      (r := (2 * v₀)⁻¹) (inv_ne_zero (mul_ne_zero two_ne_zero hv₀.ne')) ?_
    convert hn_err using 2; push_cast; rw [div_eq_inv_mul]
  exact ⟨hΔ_pos, hn_conj, hquad, hn_pos, hn_err, hn_same⟩

/-- Focus, exact squared radius `-ε²`, and `Θ(ε²)` focal length of `infCycle σ_c σ_r (u₀, v₀)`
(Definition 6.1, Lemma 6.1, Eq. (6.1), Eq. (6.2),
`parabolic1.tex:3437,3442,3446,3452`). -/
theorem infCycle_properties (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let c := infCycle σ_c σ_r (u₀, v₀)
    cycleFocus (σ_r : ℝ*) c = pointToHyperreal (u₀, v₀) ∧
      cycleDet (σ_c : ℝ*) 1 c = -Hyperreal.epsilon ^ 2 ∧
      cycleRadiusSq (σ_c : ℝ*) 1 c = -Hyperreal.epsilon ^ 2 ∧
      IsInfinitesimalRadiusCycle (σ_c : ℝ*) 1 c ∧
      IsSameOrderEps 2 (cycleRadiusSq (σ_c : ℝ*) 1 c) ∧
      IsBigOEps 4 (focalLength c - Hyperreal.epsilon ^ 2 / (4 * (v₀ : ℝ*))) ∧
      IsSameOrderEps 2 (focalLength c) := by
  intro c
  obtain ⟨_, _, hquad, hn_pos, hn_err, _⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  have hdet : cycleDet (σ_c : ℝ*) 1 c = -Hyperreal.epsilon ^ 2 := by
    rw [cycleDet_def]; simp only [c, infCycle_k, infCycle_l, infCycle_n, infCycle_m]
    linear_combination hquad
  have hrad : cycleRadiusSq (σ_c : ℝ*) 1 c = -Hyperreal.epsilon ^ 2 := by
    rw [cycleRadiusSq_def, hdet, infCycle_k, one_pow, div_one]
  have hfoc : cycleFocus (σ_r : ℝ*) c = pointToHyperreal (u₀, v₀) := by
    ext
    · rw [cycleFocus_fst, pointToHyperreal_fst]; simp [c]
    · rw [cycleFocus_snd, pointToHyperreal_snd]
      simp only [c, infCycle_k, infCycle_l, infCycle_n, infCycle_m]; field_simp [hn_pos.ne']; ring
  have hfl_err : IsBigOEps 4 (focalLength c - Hyperreal.epsilon ^ 2 / (4 * (v₀ : ℝ*))) := by
    have hfl : focalLength c - Hyperreal.epsilon ^ 2 / (4 * (v₀ : ℝ*)) =
        ((2⁻¹ : ℝ) : ℝ*) * (infCycleN σ_c σ_r v₀ - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) := by
      rw [focalLength_def]; simp only [c, infCycle_k, infCycle_n]; push_cast; ring
    rw [hfl]; exact hn_err.coe_mul _
  have hfl_same : IsSameOrderEps 2 (focalLength c) := by
    refine isSameOrderEps_of_sub_isBigOEps (m := 4) (by omega)
      (r := (4 * v₀)⁻¹) (inv_ne_zero (mul_ne_zero (by norm_num) hv₀.ne')) ?_
    convert hfl_err using 2; push_cast; rw [div_eq_inv_mul]
  exact ⟨hfoc, hdet, hrad, by rw [isInfinitesimalRadiusCycle_def, hdet]; exact
      ((isBigOEps_epsilon_pow 2).neg).isInfinitesimal (by omega),
    by rw [hrad]; exact (isSameOrderEps_epsilon_pow 2).neg, hfl_err, hfl_same⟩

/-- Uniqueness of the infinitesimal root when `σ_r ≠ σ_c`: the conjugate root `n₂` gives squared
`σ_c`-radius `-ε²` but non-infinitesimal focal length with standard part `v₀ / (σ_r - σ_c)`. -/
theorem infCycle_other_root_not_infinitesimal {σ_c σ_r : ℝ} (hσ : σ_r ≠ σ_c) (u₀ : ℝ)
    {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let Δ : ℝ* := (v₀ : ℝ*) ^ 2 - ((σ_r : ℝ*) - (σ_c : ℝ*)) * Hyperreal.epsilon ^ 2
    let n₂ : ℝ* := ((v₀ : ℝ*) + hyperrealSqrt Δ) / ((σ_r : ℝ*) - (σ_c : ℝ*))
    let mkCyc : ℝ* → CycleCoeffs ℝ* :=
      fun n' => ⟨1, u₀, n', (u₀ : ℝ*) ^ 2 + 2 * n' * v₀ - σ_r * n' ^ 2⟩
    (∀ n' : ℝ*, cycleRadiusSq (σ_c : ℝ*) 1 (mkCyc n') = -Hyperreal.epsilon ^ 2 ↔
        n' = infCycleN σ_c σ_r v₀ ∨ n' = n₂) ∧
      ¬ IsInfinitesimal (focalLength (mkCyc n₂)) := by
  intro Δ n₂ mkCyc
  obtain ⟨hΔ_pos, _, _, _, _, hn₁_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  have hdiff_r : σ_r - σ_c ≠ 0 := sub_ne_zero.mpr hσ
  have hdiff : (σ_r : ℝ*) - (σ_c : ℝ*) ≠ 0 := by
    rw [← Hyperreal.coe_sub]; exact Hyperreal.coe_ne_zero.mpr hdiff_r
  have hS_sq := sq_hyperrealSqrt hΔ_pos.le
  set n₁ := infCycleN σ_c σ_r v₀
  have hn₁_eq : n₁ = ((v₀ : ℝ*) - hyperrealSqrt Δ) / ((σ_r : ℝ*) - (σ_c : ℝ*)) := by
    dsimp only [n₁]; rw [infCycleN_def]; exact ite_eq_right_iff.mpr fun h => absurd h hσ
  have hsum : n₁ + n₂ = 2 * (v₀ : ℝ*) / ((σ_r : ℝ*) - (σ_c : ℝ*)) := by
    rw [hn₁_eq]; dsimp only [n₂]; ring
  have hprod : n₁ * n₂ = Hyperreal.epsilon ^ 2 / ((σ_r : ℝ*) - (σ_c : ℝ*)) := by
    rw [hn₁_eq]; dsimp only [n₂]; dsimp only [Δ] at hS_sq ⊢
    field_simp [hdiff]; linear_combination -hS_sq
  refine ⟨fun n' => ?_, ?_⟩
  · rw [cycleRadiusSq_eq (σ_c : ℝ*) (one_pow 2)]; dsimp only [mkCyc]
    have hfac : ((u₀ : ℝ*) ^ 2 - (σ_c : ℝ*) * n' ^ 2 -
          ((u₀ : ℝ*) ^ 2 + 2 * n' * v₀ - σ_r * n' ^ 2) * 1) / 1 ^ 2 - (-Hyperreal.epsilon ^ 2) =
        ((σ_r : ℝ*) - (σ_c : ℝ*)) * ((n' - n₁) * (n' - n₂)) := by
      calc _ = ((σ_r : ℝ*) - (σ_c : ℝ*)) * (n' ^ 2 - (n₁ + n₂) * n' + n₁ * n₂) := by
            rw [hsum, hprod]; field_simp [hdiff]; ring
        _ = _ := by ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, mul_eq_zero]
    exact ⟨fun h => (h.resolve_left hdiff).imp sub_eq_zero.mp sub_eq_zero.mp,
      fun h => Or.inr (h.imp sub_eq_zero.mpr sub_eq_zero.mpr)⟩
  · rw [focalLength_def]; dsimp only [mkCyc]
    have hfl_diff : n₂ / (2 * 1) - ((v₀ / (σ_r - σ_c) : ℝ) : ℝ*) = ((-2⁻¹ : ℝ) : ℝ*) * n₁ := by
      push_cast; linear_combination (1 / 2 : ℝ*) * hsum
    refine not_isInfinitesimal_of_sub_coe (div_ne_zero hv₀.ne' hdiff_r) ?_
    rw [hfl_diff]; exact (hn₁_same.isBigOEps.isInfinitesimal (by omega)).coe_mul _

/-- Hyperreal squared parabolic distance `(u - u')²` on `ℝ* × ℝ*`. -/
def hyperrealParabolicDistSq (y y' : ℝ* × ℝ*) : ℝ* := (y.1 - y'.1) ^ 2

theorem hyperrealParabolicDistSq_def (y y' : ℝ* × ℝ*) :
    hyperrealParabolicDistSq y y' = (y.1 - y'.1) ^ 2 := by rfl

/-- Hyperreal focal parameter `p` for `σ_r ≠ 0` and branch `sign ∈ {-1, 1}`. -/
def hyperrealFocalParam (σ σ_r sign : ℝ*) (y y' : ℝ* × ℝ*) : ℝ* :=
  σ_r * (-(y'.2 - y.2) +
    sign * hyperrealSqrt (σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2))

theorem hyperrealFocalParam_def (σ σ_r sign : ℝ*) (y y' : ℝ* × ℝ*) :
    hyperrealFocalParam σ σ_r sign y y' = σ_r * (-(y'.2 - y.2) +
      sign * hyperrealSqrt (σ_r * (y'.1 - y.1) ^ 2 + (y'.2 - y.2) ^ 2 - σ * σ_r * y'.2 ^ 2)) :=
  by rfl

/-- Hyperreal squared `σ_c`-length from the `σ_r`-focus `y` to `y'` on `ℝ* × ℝ*`. -/
def hyperrealLengthFromFocusSq (σ σ_r σ_c sign : ℝ*) (y y' : ℝ* × ℝ*) : ℝ* :=
  let p := if σ_r = 0 then ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) / (2 * (y'.2 - y.2))
    else hyperrealFocalParam σ σ_r sign y y'
  (σ_r - σ_c) * p ^ 2 - 2 * y.2 * p

theorem hyperrealLengthFromFocusSq_def (σ σ_r σ_c sign : ℝ*) (y y' : ℝ* × ℝ*) :
    hyperrealLengthFromFocusSq σ σ_r σ_c sign y y' =
      let p := if σ_r = 0 then ((y'.1 - y.1) ^ 2 - σ * y'.2 ^ 2) / (2 * (y'.2 - y.2))
        else hyperrealFocalParam σ σ_r sign y y'
      (σ_r - σ_c) * p ^ 2 - 2 * y.2 * p := by rfl

/-- Parabolic vertical-ray parameterization (Lemma 6.2, Eq. (6.3),
`parabolic1.tex:3484,3489`): `O(ε⁴)` / `O(ε³)` point expansion and exact `-ε²` squared
`σ_c`-length from the `σ_r`-focus `(u₀, v₀)` along `infCycle σ_c σ_r (u₀, v₀)`. -/
theorem infCycle_parabolic_points (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀) (u : ℝ) :
    let n := infCycleN σ_c σ_r v₀
    let v_pt := (v₀ : ℝ*) + (Hyperreal.epsilon * (u : ℝ*)) ^ 2 / (2 * n) - (σ_r : ℝ*) * n / 2
    let v_approx := (v₀ : ℝ*) + (v₀ : ℝ*) * (u : ℝ*) ^ 2 +
      (((σ_c - σ_r) * u ^ 2 - σ_r : ℝ) : ℝ*) * Hyperreal.epsilon ^ 2 / (4 * (v₀ : ℝ*))
    (∀ v' : ℝ*, cycleQuadric 0 (infCycle σ_c σ_r (u₀, v₀))
        ((u₀ : ℝ*) + Hyperreal.epsilon * (u : ℝ*), v') = 0 ↔ v' = v_pt) ∧
      v_pt = (v₀ : ℝ*) + (v₀ : ℝ*) * (u : ℝ*) ^ 2 +
        (((σ_c - σ_r) * u ^ 2 - σ_r : ℝ) : ℝ*) * n / 2 ∧
      IsBigOEps 4 (v_pt - v_approx) ∧ IsBigOEps 3 (v_pt - v_approx) ∧
      (u ≠ 0 → (σ_r = 0 ∨ σ_r ^ 2 = 1) →
        hyperrealLengthFromFocusSq 0 (σ_r : ℝ*) (σ_c : ℝ*) 1 (pointToHyperreal (u₀, v₀))
          ((u₀ : ℝ*) + Hyperreal.epsilon * (u : ℝ*), v_pt) = -Hyperreal.epsilon ^ 2) := by
  intro n v_pt v_approx
  obtain ⟨_, _, hquad, hn_pos, hn_err, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn_ne
  have hv_lin : v_pt = (v₀ : ℝ*) + (v₀ : ℝ*) * (u : ℝ*) ^ 2 +
      (((σ_c - σ_r) * u ^ 2 - σ_r : ℝ) : ℝ*) * n / 2 := by
    have heps_div : Hyperreal.epsilon ^ 2 / (2 * n) =
        (v₀ : ℝ*) + ((σ_c : ℝ*) - (σ_r : ℝ*)) * n / 2 := by
      rw [div_eq_iff h2n]; dsimp only [n]; linear_combination hquad
    dsimp only [v_pt]; rw [mul_pow, mul_div_right_comm, heps_div]; push_cast [coe_pow]; ring
  have herr4 : IsBigOEps 4 (v_pt - v_approx) := by
    have hdiff : v_pt - v_approx = ((((σ_c - σ_r) * u ^ 2 - σ_r) / 2 : ℝ) : ℝ*) *
        (n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) := by
      rw [hv_lin]; dsimp only [v_approx]; push_cast [coe_pow]; ring
    rw [hdiff]; exact hn_err.coe_mul _
  refine ⟨fun v' => ?_, hv_lin, herr4, herr4.mono (by omega), fun hu hσr => ?_⟩
  · rw [cycleQuadric_def]; simp only [infCycle_k, infCycle_l, infCycle_n, infCycle_m]
    change 1 * (((u₀ : ℝ*) + Hyperreal.epsilon * u) ^ 2 - 0 * v' ^ 2) -
        2 * u₀ * ((u₀ : ℝ*) + Hyperreal.epsilon * u) - 2 * n * v' +
        ((u₀ : ℝ*) ^ 2 + 2 * n * v₀ - σ_r * n ^ 2) = 0 ↔ v' = v_pt
    dsimp only [v_pt]
    exact ⟨fun h => mul_left_cancel₀ h2n (by field_simp [hn_ne]; linear_combination -h),
      fun h => by rw [h]; field_simp [hn_ne]; ring⟩
  · rw [hyperrealLengthFromFocusSq_def]; dsimp only
    rw [pointToHyperreal_fst, pointToHyperreal_snd]
    have hdx : (u₀ : ℝ*) + Hyperreal.epsilon * (u : ℝ*) - (u₀ : ℝ*) =
        Hyperreal.epsilon * (u : ℝ*) := by ring
    rcases hσr with rfl | hσr_sq
    · simp only [Hyperreal.coe_zero, ↓reduceIte, hdx]
      have hdv : v_pt - (v₀ : ℝ*) = (Hyperreal.epsilon * (u : ℝ*)) ^ 2 / (2 * n) := by
        dsimp only [v_pt]; simp
      have hp_eq : ((Hyperreal.epsilon * (u : ℝ*)) ^ 2 - 0 * v_pt ^ 2) /
          (2 * (v_pt - (v₀ : ℝ*))) = n := by
        rw [hdv]
        field_simp [Hyperreal.epsilon_ne_zero, Hyperreal.coe_ne_zero.mpr hu, hn_ne]; ring
      rw [hp_eq]; rw [Hyperreal.coe_zero] at hquad; dsimp only [n]; linear_combination hquad
    · have hσr_ne : (σ_r : ℝ*) ≠ 0 :=
        Hyperreal.coe_ne_zero.mpr fun h0 => by rw [h0] at hσr_sq; norm_num at hσr_sq
      simp only [hσr_ne, ↓reduceIte, hyperrealFocalParam_def, pointToHyperreal_fst,
        pointToHyperreal_snd, one_mul]
      rw [hdx, zero_mul, zero_mul, sub_zero]
      have hσr_sq' : (σ_r : ℝ*) ^ 2 = 1 := by rw [← coe_pow, hσr_sq, Hyperreal.coe_one]
      have hrad_sq : (σ_r : ℝ*) * (Hyperreal.epsilon * (u : ℝ*)) ^ 2 + (v_pt - (v₀ : ℝ*)) ^ 2 =
          ((v_pt - (v₀ : ℝ*)) + (σ_r : ℝ*) * n) ^ 2 := by
        dsimp only [v_pt]; field_simp [hn_ne]; ring
      have hpos_sum : 0 ≤ (v_pt - (v₀ : ℝ*)) + (σ_r : ℝ*) * n := by
        have hsum_eq : (v_pt - (v₀ : ℝ*)) + (σ_r : ℝ*) * n =
            ((v₀ * u ^ 2 : ℝ) : ℝ*) + ((((σ_c - σ_r) * u ^ 2 + σ_r) / 2 : ℝ) : ℝ*) * n := by
          rw [hv_lin]; push_cast [coe_pow]; ring
        have hlt := ((hn_same.isBigOEps.isInfinitesimal (by omega)).coe_mul
          (((σ_c - σ_r) * u ^ 2 + σ_r) / 2)) (v₀ * u ^ 2) (mul_pos hv₀ (sq_pos_of_ne_zero hu))
        have hge := neg_le_of_abs_le hlt.le; rw [hsum_eq]; linarith
      rw [hrad_sq, hyperrealSqrt_sq hpos_sum]
      have hp_eq : (σ_r : ℝ*) * (-(v_pt - (v₀ : ℝ*)) + ((v_pt - (v₀ : ℝ*)) + (σ_r : ℝ*) * n)) =
          n := by linear_combination n * hσr_sq'
      rw [hp_eq]; dsimp only [n]; linear_combination hquad

/-- Points `Q = (u₀ + ε u, v₀ - δ)` (`δ > 0`) strictly below `F = (u₀, v₀)` in ordinary scale have
infinitesimal parabolic distance to `F`, but non-infinitesimal focal parameter (`2 δ + O(ε²)`) and
non-infinitesimal squared focal length whenever `(1 - σ_c) * δ ≠ v₀`. -/
theorem below_focus_parabolic_dist_vs_focal_length (σ_c u₀ v₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : ℝ) :
    let F := pointToHyperreal (u₀, v₀)
    let Q : ℝ* × ℝ* := ((u₀ : ℝ*) + Hyperreal.epsilon * (u : ℝ*), ((v₀ - δ : ℝ) : ℝ*))
    IsInfinitesimal (hyperrealParabolicDistSq F Q) ∧
      ¬ IsInfinitesimal (hyperrealFocalParam 0 1 1 F Q) ∧
      ((1 - σ_c) * δ ≠ v₀ →
        ¬ IsInfinitesimal (hyperrealLengthFromFocusSq 0 1 (σ_c : ℝ*) 1 F Q)) := by
  intro F Q
  have hdist : hyperrealParabolicDistSq F Q = ((u ^ 2 : ℝ) : ℝ*) * Hyperreal.epsilon ^ 2 := by
    rw [hyperrealParabolicDistSq_def]; dsimp only [F, Q]
    rw [pointToHyperreal_fst]; push_cast [coe_pow]; ring
  have hδ' : (0 : ℝ*) < (δ : ℝ*) := Hyperreal.coe_pos.mpr hδ
  have hu_nn : 0 ≤ Hyperreal.epsilon ^ 2 * (u : ℝ*) ^ 2 :=
    mul_nonneg (epsilon_pow_pos 2).le (sq_nonneg _)
  set R := hyperrealSqrt (Hyperreal.epsilon ^ 2 * (u : ℝ*) ^ 2 + (δ : ℝ*) ^ 2)
  have hR_ge : (δ : ℝ*) ≤ R := (hyperrealSqrt_sq hδ'.le).symm.trans_le
    (hyperrealSqrt_le_hyperrealSqrt (by linarith))
  have hR_pos : 0 < R + (δ : ℝ*) := by linarith
  have hR_sq : R ^ 2 = Hyperreal.epsilon ^ 2 * (u : ℝ*) ^ 2 + (δ : ℝ*) ^ 2 :=
    sq_hyperrealSqrt (add_nonneg hu_nn (sq_nonneg _))
  have hR_bigO : IsBigOEps 2 (R - (δ : ℝ*)) := by
    have hR_diff : R - (δ : ℝ*) = (Hyperreal.epsilon ^ 2 * (u : ℝ*) ^ 2) / (R + (δ : ℝ*)) := by
      rw [eq_div_iff hR_pos.ne']; linear_combination hR_sq
    rw [hR_diff, mul_comm (Hyperreal.epsilon ^ 2), ← coe_pow]
    exact ((isBigOEps_epsilon_pow 2).coe_mul (u ^ 2)).div_of_abs_ge hδ
      (by rw [abs_of_pos hR_pos]; linarith)
  have hp_eq : hyperrealFocalParam 0 1 1 F Q = ((2 * δ : ℝ) : ℝ*) + (R - (δ : ℝ*)) := by
    rw [hyperrealFocalParam_def]; dsimp only [F, Q]
    rw [pointToHyperreal_fst, pointToHyperreal_snd]
    have hrad : (1 : ℝ*) * ((u₀ : ℝ*) + Hyperreal.epsilon * (u : ℝ*) - (u₀ : ℝ*)) ^ 2 +
        (((v₀ - δ : ℝ) : ℝ*) - (v₀ : ℝ*)) ^ 2 - 0 * 1 * ((v₀ - δ : ℝ) : ℝ*) ^ 2 =
        Hyperreal.epsilon ^ 2 * (u : ℝ*) ^ 2 + (δ : ℝ*) ^ 2 := by push_cast; ring
    rw [hrad]; push_cast; ring
  have hp_inf : IsInfinitesimal (hyperrealFocalParam 0 1 1 F Q - ((2 * δ : ℝ) : ℝ*)) := by
    rw [hp_eq, add_sub_cancel_left]; exact hR_bigO.isInfinitesimal (by omega)
  refine ⟨by rw [hdist]; exact ((isBigOEps_epsilon_pow 2).coe_mul _).isInfinitesimal (by omega),
    not_isInfinitesimal_of_sub_coe (mul_ne_zero two_ne_zero hδ.ne') hp_inf, fun hne => ?_⟩
  rw [hyperrealLengthFromFocusSq_def]
  simp only [one_ne_zero, ↓reduceIte]
  rw [show F.2 = (v₀ : ℝ*) from pointToHyperreal_snd (u₀, v₀)]
  set e := R - (δ : ℝ*)
  have hlen_diff : ((1 : ℝ*) - (σ_c : ℝ*)) * hyperrealFocalParam 0 1 1 F Q ^ 2 -
      2 * (v₀ : ℝ*) * hyperrealFocalParam 0 1 1 F Q - ((4 * δ * ((1 - σ_c) * δ - v₀) : ℝ) : ℝ*) =
      (((1 : ℝ*) - (σ_c : ℝ*)) * (4 * (δ : ℝ*) + e) - 2 * (v₀ : ℝ*)) * e := by
    rw [hp_eq]; push_cast; ring
  have he_O0 : IsBigOEps 0 (((1 : ℝ*) - (σ_c : ℝ*)) * (4 * (δ : ℝ*) + e) - 2 * (v₀ : ℝ*)) := by
    have h4e : IsBigOEps 0 (4 * (δ : ℝ*) + e) := by
      have hcast : 4 * (δ : ℝ*) = ((4 * δ : ℝ) : ℝ*) := by push_cast; ring
      rw [hcast]; exact (isBigOEps_zero_coe _).add (hR_bigO.mono (by omega))
    have h1c : (1 : ℝ*) - (σ_c : ℝ*) = ((1 - σ_c : ℝ) : ℝ*) := (Hyperreal.coe_sub 1 σ_c).symm
    have h2v : 2 * (v₀ : ℝ*) = ((2 * v₀ : ℝ) : ℝ*) := by push_cast; ring
    rw [h1c, h2v]; exact (h4e.coe_mul _).sub (isBigOEps_zero_coe _)
  refine not_isInfinitesimal_of_sub_coe (r := 4 * δ * ((1 - σ_c) * δ - v₀))
    (mul_ne_zero (mul_ne_zero (by norm_num) hδ.ne') (sub_ne_zero.mpr hne)) ?_
  rw [hlen_diff]; exact (he_O0.mul hR_bigO).isInfinitesimal (by omega)

private lemma infCycle_transform_k_l (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let c_img := transformCycleCoeffs (infCycle σ_c σ_r (u₀, v₀)) (sl2ToHyperreal g)
    let n := infCycleN σ_c σ_r v₀
    let δm : ℝ* := 2 * n * v₀ - σ_r * n ^ 2
    let P₀ : ℝ := g.1 1 0 * u₀ + g.1 1 1
    let Q₀ : ℝ := g.1 0 0 * u₀ + g.1 0 1
    IsBigOEps 2 δm ∧
      c_img.k = ((P₀ ^ 2 : ℝ) : ℝ*) + ((g.1 1 0 ^ 2 : ℝ) : ℝ*) * δm ∧
      c_img.l = ((P₀ * Q₀ : ℝ) : ℝ*) + ((g.1 0 0 * g.1 1 0 : ℝ) : ℝ*) * δm ∧
      (P₀ ≠ 0 → ((P₀ ^ 2 / 2 : ℝ) : ℝ*) ≤ |c_img.k| ∧ c_img.k ≠ 0) := by
  intro c_img n δm P₀ Q₀
  obtain ⟨_, _, _, _, _, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  have hδm : IsBigOEps 2 δm := by
    have h1 : 2 * n * (v₀ : ℝ*) = ((2 * v₀ : ℝ) : ℝ*) * n := by push_cast; ring
    have h2 : (σ_r : ℝ*) * n ^ 2 = (σ_r : ℝ*) * (n * n) := by ring
    dsimp only [δm]; rw [h1, h2]
    exact (hn_same.isBigOEps.coe_mul _).sub
      (((hn_same.isBigOEps.mul hn_same.isBigOEps).coe_mul σ_r).mono (by omega))
  have hk_eq : c_img.k = ((P₀ ^ 2 : ℝ) : ℝ*) + ((g.1 1 0 ^ 2 : ℝ) : ℝ*) * δm := by
    dsimp only [c_img, P₀, δm, n]; rw [transformCycleCoeffs_k]
    simp only [sl2ToHyperreal_apply, infCycle_k, infCycle_l, infCycle_m]
    push_cast [coe_pow]; ring
  have hl_eq : c_img.l = ((P₀ * Q₀ : ℝ) : ℝ*) + ((g.1 0 0 * g.1 1 0 : ℝ) : ℝ*) * δm := by
    dsimp only [c_img, P₀, Q₀, δm, n]; rw [transformCycleCoeffs_l]
    simp only [sl2ToHyperreal_apply, infCycle_k, infCycle_l, infCycle_m]
    push_cast [coe_pow]; ring
  refine ⟨hδm, hk_eq, hl_eq, fun hP => ?_⟩
  have hk_diff : IsBigOEps 2 (c_img.k - ((P₀ ^ 2 : ℝ) : ℝ*)) := by
    rw [hk_eq, add_sub_cancel_left]; exact hδm.coe_mul _
  obtain ⟨hk_ge, hk_ne⟩ := abs_ge_half_of_sub_isInfinitesimal (pow_ne_zero 2 hP)
    (hk_diff.isInfinitesimal (by omega))
  rw [abs_of_pos (sq_pos_of_ne_zero hP)] at hk_ge; exact ⟨hk_ge, hk_ne⟩

/-- `SL(2, ℝ)`-conjugation invariance of `infCycle` (Lemma 6.3,
`parabolic1.tex:3517`): exact `σ_c`-determinant `-ε²` (`Θ(ε²)`) for every `g ∈ SL(2, ℝ)`, and
`Θ(ε²)` squared `σ_c`-radius whenever `g₁₀ u₀ + g₁₁ ≠ 0`. -/
theorem infCycle_sl2_invariance (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let c_img := transformCycleCoeffs (infCycle σ_c σ_r (u₀, v₀)) (sl2ToHyperreal g)
    cycleDet (σ_c : ℝ*) 1 c_img = -Hyperreal.epsilon ^ 2 ∧
      IsInfinitesimalRadiusCycle (σ_c : ℝ*) 1 c_img ∧
      IsSameOrderEps 2 (cycleDet (σ_c : ℝ*) 1 c_img) ∧
      (g.1 1 0 * u₀ + g.1 1 1 ≠ 0 → IsSameOrderEps 2 (cycleRadiusSq (σ_c : ℝ*) 1 c_img)) := by
  intro c_img
  obtain ⟨_, hdet₀, _, _, _, _, _⟩ := infCycle_properties σ_c σ_r u₀ hv₀
  have hdet : cycleDet (σ_c : ℝ*) 1 c_img = -Hyperreal.epsilon ^ 2 := by
    dsimp only [c_img]; rw [cycleDet_transformCycleCoeffs, hdet₀]
  refine ⟨hdet, by rw [isInfinitesimalRadiusCycle_def, hdet]; exact
      ((isBigOEps_epsilon_pow 2).neg).isInfinitesimal (by omega),
    by rw [hdet]; exact (isSameOrderEps_epsilon_pow 2).neg, fun hP => ?_⟩
  obtain ⟨hδm, hk_eq, _, hk_bnd⟩ := infCycle_transform_k_l σ_c σ_r u₀ hv₀ g
  obtain ⟨hk_ge, hk_ne⟩ := hk_bnd hP
  set P₀ : ℝ := g.1 1 0 * u₀ + g.1 1 1
  set K : ℝ* := c_img.k
  have hk_diff : IsBigOEps 2 (K - ((P₀ ^ 2 : ℝ) : ℝ*)) := by
    rw [hk_eq, add_sub_cancel_left]; exact hδm.coe_mul _
  have hk2_ge : (((P₀ ^ 2 / 2) ^ 2 : ℝ) : ℝ*) ≤ |K ^ 2| := by
    rw [abs_pow, coe_pow]
    exact pow_le_pow_left₀ (Hyperreal.coe_nonneg.mpr (by positivity)) hk_ge 2
  have hk2_diff : IsBigOEps 2 (K ^ 2 - ((P₀ ^ 4 : ℝ) : ℝ*)) := by
    have hfac : K ^ 2 - ((P₀ ^ 4 : ℝ) : ℝ*) = (K - ((P₀ ^ 2 : ℝ) : ℝ*)) *
        ((K - ((P₀ ^ 2 : ℝ) : ℝ*)) + ((2 * P₀ ^ 2 : ℝ) : ℝ*)) := by
      rw [coe_pow P₀ 4, Hyperreal.coe_mul, Hyperreal.coe_ofNat, coe_pow P₀ 2]; ring
    rw [hfac, show (2 : ℕ) = 2 + 0 from rfl]
    exact hk_diff.mul ((hk_diff.mono (by omega)).add (isBigOEps_zero_coe _))
  have hrad_diff : cycleRadiusSq (σ_c : ℝ*) 1 c_img - ((-1 / P₀ ^ 4 : ℝ) : ℝ*) *
      Hyperreal.epsilon ^ 2 = (((P₀ ^ 4)⁻¹ : ℝ) : ℝ*) *
        ((Hyperreal.epsilon ^ 2 * (K ^ 2 - ((P₀ ^ 4 : ℝ) : ℝ*))) / K ^ 2) := by
    rw [cycleRadiusSq_def, hdet, show c_img.k = K from rfl, Hyperreal.coe_div, Hyperreal.coe_neg,
      Hyperreal.coe_one, coe_pow, Hyperreal.coe_inv, coe_pow]
    field_simp [hk_ne, Hyperreal.coe_ne_zero.mpr hP]; ring
  refine isSameOrderEps_of_sub_isBigOEps (m := 4) (r := -1 / P₀ ^ 4) (by omega)
    (div_ne_zero (by norm_num) (pow_ne_zero 4 hP)) ?_
  rw [hrad_diff]
  exact (((isBigOEps_epsilon_pow 2).mul hk2_diff).div_of_abs_ge
    (sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero 2 hP) two_ne_zero)) hk2_ge).coe_mul _

/-- Cycle-conjugation determinant scaling `det(c₁ c c₁) = det(c₁)² det(c)` and preservation of
`IsInfinitesimalRadiusCycle` and `IsBigOEps k` when `det(c₁) = O(1)`. -/
theorem cycleConjCoeffs_infinitesimal_invariance (σ_c s₁ : ℝ*) {s : ℝ*} (hs : s ^ 2 = 1)
    (c₁ c : CycleCoeffs ℝ*) (k : ℕ) :
    cycleDet σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c) =
        cycleDet σ_c s₁ c₁ ^ 2 * cycleDet σ_c s c ∧
      (IsBigOEps 0 (cycleDet σ_c s₁ c₁) → IsInfinitesimalRadiusCycle σ_c s c →
        IsInfinitesimalRadiusCycle σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c)) ∧
      (IsBigOEps 0 (cycleDet σ_c s₁ c₁) → IsBigOEps k (cycleDet σ_c s c) →
        IsBigOEps k (cycleDet σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c))) := by
  have hinner := cycleInnerRe_cycleConjCoeffs σ_c s₁ hs c₁ c c
  rw [cycleInnerRe_self, cycleInnerRe_self] at hinner
  have hdet : cycleDet σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c) =
      cycleDet σ_c s₁ c₁ ^ 2 * cycleDet σ_c s c :=
    mul_left_cancel₀ (by norm_num : (-2 : ℝ*) ≠ 0) (by linear_combination hinner)
  refine ⟨hdet, fun hbdd hinf => ?_, fun hbdd hO => ?_⟩
  · rw [isInfinitesimalRadiusCycle_def] at hinf ⊢; rw [hdet]
    have hsq := hbdd.mul hbdd; rw [isBigOEps_def] at hsq; obtain ⟨C, _, hC⟩ := hsq
    rw [pow_zero, mul_one, ← sq] at hC; exact hinf.mul_of_bdd_left ⟨C, hC⟩
  · rw [hdet, sq]; simpa using (hbdd.mul hbdd).mul hO

/-- Orthogonality and focal orthogonality of infinitesimal-radius cycles (Lemma 6.4,
Eq. (6.4), `parabolic1.tex:3543,3558,3562`): for
`c = infCycle σ_c σ_r (u₀, v₀)` (`0 < v₀`) and `d : CycleCoeffs ℝ`, `cycleInnerRe` and
`(cycleConjCoeffs _ 1 1 d c).n / d.n` equal `cycleQuadric 0 d (u₀, 0) + O(ε²)`, while
`(2 v₀ / ε²) * (cycleConjCoeffs _ 1 1 c d).n` equals `cycleQuadric 0 d (u₀, v₀) + O(ε²)`. -/
theorem infCycle_orthogonality_and_fOrthogonality (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (d : CycleCoeffs ℝ) :
    let c := infCycle σ_c σ_r (u₀, v₀)
    let c_breve := cycleToHyperreal d
    let q₀ : ℝ := cycleQuadric 0 d (u₀, 0)
    let q_f : ℝ := cycleQuadric 0 d (u₀, v₀)
    IsBigOEps 2 (cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*)) ∧
      (IsInfinitesimal (cycleInnerRe (σ_c : ℝ*) 1 c c_breve) ↔ q₀ = 0) ∧
      (d.n ≠ 0 →
        IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n / (d.n : ℝ*) - (q₀ : ℝ*)) ∧
        (IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n) ↔ q₀ = 0)) ∧
      IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_breve).n - (q_f : ℝ*)) ∧
      (IsInfinitesimal ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
          (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_breve).n) ↔ q_f = 0) := by
  intro c c_breve q₀ q_f
  obtain ⟨_, _, _, _, hn_err, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  obtain ⟨_, hdet_c, _, _, _, _, _⟩ := infCycle_properties σ_c σ_r u₀ hv₀
  set n := infCycleN σ_c σ_r v₀
  have hinner_diff : cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*) =
      ((2 * σ_c * d.n + 2 * v₀ * d.k : ℝ) : ℝ*) * n - ((σ_r * d.k : ℝ) : ℝ*) * (n * n) := by
    dsimp only [q₀]; rw [cycleInnerRe_eq, cycleQuadric_def]
    simp only [c, c_breve, infCycle_k, infCycle_l, infCycle_n, infCycle_m, cycleToHyperreal_k,
      cycleToHyperreal_l, cycleToHyperreal_n, cycleToHyperreal_m, n]
    push_cast [coe_pow]; ring
  have hinner_O2 : IsBigOEps 2 (cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*)) := by
    rw [hinner_diff]; exact (hn_same.isBigOEps.coe_mul _).sub
      (((hn_same.isBigOEps.mul hn_same.isBigOEps).coe_mul _).mono (by omega))
  have hiff_std : ∀ (X : ℝ*) (q : ℝ), IsInfinitesimal (X - (q : ℝ*)) →
      (IsInfinitesimal X ↔ q = 0) := fun X q hXq =>
    ⟨fun hX => isInfinitesimal_coe_iff.mp (by simpa using hX.sub hXq),
     fun hq => by rw [hq, Hyperreal.coe_zero, sub_zero] at hXq; exact hXq⟩
  have hconj_id : ∀ x y : CycleCoeffs ℝ*, (cycleConjCoeffs (σ_c : ℝ*) 1 1 x y).n =
      y.n * cycleDet (σ_c : ℝ*) 1 x + x.n * cycleInnerRe (σ_c : ℝ*) 1 x y := fun x y => by
    rw [cycleConjCoeffs_n, cycleDet_def, cycleInnerRe_eq]; ring
  have h1_f : d.n ≠ 0 →
      IsBigOEps 2 ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n / (d.n : ℝ*) - (q₀ : ℝ*)) ∧
      (IsInfinitesimal ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n) ↔ q₀ = 0) := fun hdn => by
    have hdn' : (d.n : ℝ*) ≠ 0 := Hyperreal.coe_ne_zero.mpr hdn
    have hdet_d : cycleDet (σ_c : ℝ*) 1 c_breve = ((cycleDet σ_c 1 d : ℝ) : ℝ*) := by
      rw [cycleDet_def, cycleDet_def]; simp only [c_breve, cycleToHyperreal_k,
        cycleToHyperreal_l, cycleToHyperreal_n, cycleToHyperreal_m]; push_cast [coe_pow]; ring
    have hdiv_eq : (cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n / (d.n : ℝ*) - (q₀ : ℝ*) =
        ((cycleDet σ_c 1 d / d.n : ℝ) : ℝ*) * n +
          (cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*)) := by
      rw [hconj_id c_breve c, cycleInnerRe_comm, hdet_d]
      simp only [c, c_breve, infCycle_n, cycleToHyperreal_n, n]
      push_cast; field_simp [hdn']; ring
    have hO2 : IsBigOEps 2
        ((cycleConjCoeffs (σ_c : ℝ*) 1 1 c_breve c).n / (d.n : ℝ*) - (q₀ : ℝ*)) := by
      rw [hdiv_eq]; exact (hn_same.isBigOEps.coe_mul _).add hinner_O2
    refine ⟨hO2, ?_⟩
    rw [← hiff_std _ _ (hO2.isInfinitesimal (by omega))]
    exact ⟨fun h => by simpa [div_eq_inv_mul] using h.coe_mul d.n⁻¹,
      fun h => by have hm := h.coe_mul d.n; rwa [mul_div_cancel₀ _ hdn'] at hm⟩
  have h2_eq : (2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
      (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_breve).n - (q_f : ℝ*) =
      ((2 * v₀ * q₀ : ℝ) : ℝ*) *
        ((n - Hyperreal.epsilon ^ 2 / (2 * (v₀ : ℝ*))) / Hyperreal.epsilon ^ 2) +
      ((2 * v₀ : ℝ) : ℝ*) * (n / Hyperreal.epsilon ^ 2) *
        (cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*)) := by
    rw [hconj_id c c_breve, hdet_c]
    have hq_rel : (q_f : ℝ*) = (q₀ : ℝ*) - 2 * (d.n : ℝ*) * (v₀ : ℝ*) := by
      dsimp only [q_f, q₀]; rw [cycleQuadric_def, cycleQuadric_def]; push_cast; ring
    rw [hq_rel]; simp only [c, c_breve, infCycle_n, cycleToHyperreal_n, n]
    push_cast; field_simp [(epsilon_pow_pos 2).ne', Hyperreal.coe_ne_zero.mpr hv₀.ne']; ring
  have h2_O2 : IsBigOEps 2 ((2 * (v₀ : ℝ*) / Hyperreal.epsilon ^ 2) *
      (cycleConjCoeffs (σ_c : ℝ*) 1 1 c c_breve).n - (q_f : ℝ*)) := by
    rw [h2_eq]
    have ht1 := (hn_err.div_epsilon_pow (k := 2) (m := 2)).coe_mul (2 * v₀ * q₀)
    have ht2 : IsBigOEps 2 (((2 * v₀ : ℝ) : ℝ*) * (n / Hyperreal.epsilon ^ 2) *
        (cycleInnerRe (σ_c : ℝ*) 1 c c_breve - (q₀ : ℝ*))) := by
      simpa [mul_assoc] using
        (((hn_same.isBigOEps.div_epsilon_pow (k := 0) (m := 2)).coe_mul (2 * v₀)).mul hinner_O2)
    exact ht1.add ht2
  exact ⟨hinner_O2, hiff_std _ _ (hinner_O2.isInfinitesimal (by omega)), h1_f, h2_O2,
    hiff_std _ _ (h2_O2.isInfinitesimal (by omega))⟩

end InfinitesimalRadiusCycles

/-! ### 3. Infinitesimal Conformality, Non-Parabolic Counterexamples, and Dual Numbers (§6.2) -/

section InfinitesimalConformality

/-- Pointwise infinitesimal conformality of `g ∈ SL(2, ℝ)` at `p₀` with respect to length from
the `σ_r`-focus and `σ_c`-radius (Definition 6.2,
`parabolic1.tex:3581`). -/
def IsInfinitesimallyConformalFocusAt (σ σ_c σ_r : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p₀ : ℝ × ℝ) : Prop :=
  let c_img := transformCycleCoeffs (infCycle σ_c σ_r p₀) (sl2ToHyperreal g)
  let f_img := cycleFocus (σ_r : ℝ*) c_img
  let gp₀ := moebiusAct (σ : ℝ*) (sl2ToHyperreal g) (pointToHyperreal p₀)
  IsSameOrderEps 2 (cycleRadiusSq (σ_c : ℝ*) 1 c_img) ∧
    IsBigOEps 2 (f_img.1 - gp₀.1) ∧ IsBigOEps 2 (f_img.2 - gp₀.2)

theorem isInfinitesimallyConformalFocusAt_def (σ σ_c σ_r : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p₀ : ℝ × ℝ) :
    IsInfinitesimallyConformalFocusAt σ σ_c σ_r g p₀ ↔
      let c_img := transformCycleCoeffs (infCycle σ_c σ_r p₀) (sl2ToHyperreal g)
      let f_img := cycleFocus (σ_r : ℝ*) c_img
      let gp₀ := moebiusAct (σ : ℝ*) (sl2ToHyperreal g) (pointToHyperreal p₀)
      IsSameOrderEps 2 (cycleRadiusSq (σ_c : ℝ*) 1 c_img) ∧
        IsBigOEps 2 (f_img.1 - gp₀.1) ∧ IsBigOEps 2 (f_img.2 - gp₀.2) := by rfl

/-- Group-wide `SL(2, ℝ)` infinitesimal conformality with respect to length from focus
(Definition 6.2, `parabolic1.tex:3581`). -/
def IsSL2InfinitesimallyConformalFocus (σ σ_c σ_r : ℝ) : Prop :=
  ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p₀ : ℝ × ℝ),
    0 < p₀.2 → cliffNormSq (moebiusDenom σ g p₀) ≠ 0 →
    IsInfinitesimallyConformalFocusAt σ σ_c σ_r g p₀

theorem isSL2InfinitesimallyConformalFocus_def (σ σ_c σ_r : ℝ) :
    IsSL2InfinitesimallyConformalFocus σ σ_c σ_r ↔
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (p₀ : ℝ × ℝ),
        0 < p₀.2 → cliffNormSq (moebiusDenom σ g p₀) ≠ 0 →
        IsInfinitesimallyConformalFocusAt σ σ_c σ_r g p₀ := by rfl

/-- Parabolic infinitesimal focus conformality (`σ = 0`, Definition 6.2, Proposition 6.1,
`parabolic1.tex:3581,3609`): for `0 < v₀` and `g₁₀ u₀ + g₁₁ ≠ 0`, the `σ_r`-focus of the
transformed `infCycle` is displaced from `moebiusAct 0 g (u₀, v₀)` by `O(ε²)`. -/
theorem infinitesimal_conformal_focus_parabolic (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hP : g.1 1 0 * u₀ + g.1 1 1 ≠ 0) :
    IsInfinitesimallyConformalFocusAt 0 σ_c σ_r g (u₀, v₀) := by
  rw [isInfinitesimallyConformalFocusAt_def]; dsimp only; rw [Hyperreal.coe_zero]
  obtain ⟨_, _, _, hrad_same⟩ := infCycle_sl2_invariance σ_c σ_r u₀ hv₀ g
  obtain ⟨_, _, _, hn_pos, _, _⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  obtain ⟨hδm, hk_eq, hl_eq, hk_bnd⟩ := infCycle_transform_k_l σ_c σ_r u₀ hv₀ g
  obtain ⟨hk_ge, hk_ne⟩ := hk_bnd hP
  set c_img := transformCycleCoeffs (infCycle σ_c σ_r (u₀, v₀)) (sl2ToHyperreal g)
  set n := infCycleN σ_c σ_r v₀
  set P₀ : ℝ := g.1 1 0 * u₀ + g.1 1 1
  set Q₀ : ℝ := g.1 0 0 * u₀ + g.1 0 1
  set δm : ℝ* := 2 * n * v₀ - σ_r * n ^ 2
  have hP'_ne : (P₀ : ℝ*) ≠ 0 := Hyperreal.coe_ne_zero.mpr hP
  have hdet_g : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]; exact g.prop
  have hQP : ((g.1 0 0 : ℝ*) * u₀ + g.1 0 1) * ((g.1 1 0 : ℝ*) * u₀ + g.1 1 1) =
      (Q₀ : ℝ*) * (P₀ : ℝ*) := by dsimp only [P₀, Q₀]; push_cast; ring
  have hPsq : ((g.1 1 0 : ℝ*) * u₀ + g.1 1 1) ^ 2 = (P₀ : ℝ*) ^ 2 := by
    dsimp only [P₀]; push_cast; ring
  have hf_fst : (cycleFocus (σ_r : ℝ*) c_img).1 -
      (moebiusAct (0 : ℝ*) (sl2ToHyperreal g) (pointToHyperreal (u₀, v₀))).1 =
      ((g.1 1 0 / P₀ : ℝ) : ℝ*) * (δm / c_img.k) := by
    rw [cycleFocus_fst, moebiusAct_fst]
    simp only [sl2ToHyperreal_apply, pointToHyperreal_fst, pointToHyperreal_snd,
      zero_mul, sub_zero]
    rw [hQP, hPsq]
    have hdet' : (g.1 0 0 : ℝ*) * (P₀ : ℝ*) - (g.1 1 0 : ℝ*) * (Q₀ : ℝ*) = 1 := by
      dsimp only [P₀, Q₀]; exact_mod_cast (by linear_combination hdet_g :
        g.1 0 0 * (g.1 1 0 * u₀ + g.1 1 1) - g.1 1 0 * (g.1 0 0 * u₀ + g.1 0 1) = 1)
    have hP2_ne' : (P₀ : ℝ*) ^ 2 ≠ 0 := pow_ne_zero 2 hP'_ne
    rw [Hyperreal.coe_div, div_mul_div_comm, div_sub_div _ _ hk_ne hP2_ne',
      div_eq_div_iff (mul_ne_zero hk_ne hP2_ne') (mul_ne_zero hP'_ne hk_ne)]
    have hnum_eq : c_img.l * (P₀ : ℝ*) ^ 2 - c_img.k * ((Q₀ : ℝ*) * (P₀ : ℝ*)) =
        (P₀ : ℝ*) * (g.1 1 0 : ℝ*) * δm := by
      rw [hl_eq, hk_eq]; push_cast [coe_pow]
      linear_combination (P₀ : ℝ*) * (g.1 1 0 : ℝ*) * δm * hdet'
    rw [hnum_eq]; ring
  have hdet_r : cycleDet (σ_r : ℝ*) 1 c_img = -2 * n * (v₀ : ℝ*) := by
    dsimp only [c_img]; rw [cycleDet_transformCycleCoeffs, cycleDet_def]
    simp only [infCycle_k, infCycle_l, infCycle_n, infCycle_m, n]; ring
  have hf_snd_val : (cycleFocus (σ_r : ℝ*) c_img).2 = (v₀ : ℝ*) / c_img.k := by
    have h := congrArg Prod.snd (cycleFocus_eq_neg_cycleDet (σ_r : ℝ*) (one_pow 2) c_img)
    have hn_ne : infCycleN σ_c σ_r v₀ ≠ 0 := hn_pos.ne'
    dsimp only at h; rw [h, hdet_r, transformCycleCoeffs_n, infCycle_n]
    dsimp only [n]; field_simp [hn_ne, hk_ne]
  have hf_snd : (cycleFocus (σ_r : ℝ*) c_img).2 -
      (moebiusAct (0 : ℝ*) (sl2ToHyperreal g) (pointToHyperreal (u₀, v₀))).2 =
      ((-v₀ * g.1 1 0 ^ 2 / P₀ ^ 2 : ℝ) : ℝ*) * (δm / c_img.k) := by
    rw [hf_snd_val, moebiusAct_snd]
    simp only [sl2ToHyperreal_apply, pointToHyperreal_fst, pointToHyperreal_snd,
      zero_mul, sub_zero]
    rw [hPsq]
    have hdiff_k : (P₀ : ℝ*) ^ 2 - c_img.k = -(((g.1 1 0 ^ 2 : ℝ) : ℝ*) * δm) := by
      rw [hk_eq]; push_cast [coe_pow]; ring
    push_cast [coe_pow] at hdiff_k ⊢; field_simp [hk_ne, hP'_ne]
    linear_combination (v₀ : ℝ*) * hdiff_k
  have hquot_O2 : IsBigOEps 2 (δm / c_img.k) :=
    hδm.div_of_abs_ge (half_pos (sq_pos_of_ne_zero hP)) hk_ge
  exact ⟨hrad_same hP, by rw [hf_fst]; exact hquot_O2.coe_mul _,
    by rw [hf_snd]; exact hquot_O2.coe_mul _⟩

/-- Non-parabolic counterexamples (`σ = -1` with `subgroupN' (-1)` giving `(1/2, 1/2)` and `σ = 1`
with `subgroupN' (-1/2)` giving `(-2/3, 4/3)` at `p₀ = (0, 1)`), while the `σ_r`-focus of the
image cycle has standard part `(0, 1)` for every `σ_c, σ_r : ℝ`. -/
theorem errata_prop6_8_nonparabolic_counterexample (σ_c σ_r : ℝ) :
    let p₀ : ℝ × ℝ := (0, 1)
    let g_ell := subgroupN' (-1 : ℝ)
    let f_ell := cycleFocus (σ_r : ℝ*)
      (transformCycleCoeffs (infCycle σ_c σ_r p₀) (sl2ToHyperreal g_ell))
    let gp_ell := moebiusAct (-1 : ℝ*) (sl2ToHyperreal g_ell) (pointToHyperreal p₀)
    let g_hyp := subgroupN' (-1 / 2 : ℝ)
    let f_hyp := cycleFocus (σ_r : ℝ*)
      (transformCycleCoeffs (infCycle σ_c σ_r p₀) (sl2ToHyperreal g_hyp))
    let gp_hyp := moebiusAct (1 : ℝ*) (sl2ToHyperreal g_hyp) (pointToHyperreal p₀)
    IsInfinitesimal f_ell.1 ∧ IsInfinitesimal (f_ell.2 - 1) ∧
      gp_ell = ((1 / 2 : ℝ*), (1 / 2 : ℝ*)) ∧
      ¬ IsInfinitesimal (f_ell.1 - gp_ell.1) ∧ ¬ IsInfinitesimal (f_ell.2 - gp_ell.2) ∧
      ¬ IsInfinitesimallyConformalFocusAt (-1) σ_c σ_r g_ell p₀ ∧
      IsInfinitesimal f_hyp.1 ∧ IsInfinitesimal (f_hyp.2 - 1) ∧
      gp_hyp = ((-2 / 3 : ℝ*), (4 / 3 : ℝ*)) ∧
      ¬ IsInfinitesimal (f_hyp.1 - gp_hyp.1) ∧ ¬ IsInfinitesimal (f_hyp.2 - gp_hyp.2) ∧
      ¬ IsInfinitesimallyConformalFocusAt 1 σ_c σ_r g_hyp p₀ := by
  intro p₀ g_ell f_ell gp_ell g_hyp f_hyp gp_hyp
  have hpar_ell := infinitesimal_conformal_focus_parabolic σ_c σ_r 0 one_pos g_ell
    (by simp [g_ell])
  have hpar_hyp := infinitesimal_conformal_focus_parabolic σ_c σ_r 0 one_pos g_hyp
    (by simp [g_hyp])
  rw [isInfinitesimallyConformalFocusAt_def] at hpar_ell hpar_hyp
  obtain ⟨_, h1_ell, h2_ell⟩ := hpar_ell; obtain ⟨_, h1_hyp, h2_hyp⟩ := hpar_hyp
  rw [Hyperreal.coe_zero] at h1_ell h2_ell h1_hyp h2_hyp
  have h0_ell :
      moebiusAct (0 : ℝ*) (sl2ToHyperreal g_ell) (pointToHyperreal (0, 1)) = (0, 1) := by
    ext <;> simp [moebiusAct_fst, moebiusAct_snd, g_ell]
  have h0_hyp :
      moebiusAct (0 : ℝ*) (sl2ToHyperreal g_hyp) (pointToHyperreal (0, 1)) = (0, 1) := by
    ext <;> simp [moebiusAct_fst, moebiusAct_snd, g_hyp]
  have hf_ell1 : IsInfinitesimal f_ell.1 := by
    have h := h1_ell.isInfinitesimal (by omega); rwa [h0_ell, sub_zero] at h
  have hf_ell2 : IsInfinitesimal (f_ell.2 - 1) := by
    have h := h2_ell.isInfinitesimal (by omega); rwa [h0_ell] at h
  have hf_hyp1 : IsInfinitesimal f_hyp.1 := by
    have h := h1_hyp.isInfinitesimal (by omega); rwa [h0_hyp, sub_zero] at h
  have hf_hyp2 : IsInfinitesimal (f_hyp.2 - 1) := by
    have h := h2_hyp.isInfinitesimal (by omega); rwa [h0_hyp] at h
  have hgp_ell : gp_ell = ((1 / 2 : ℝ*), (1 / 2 : ℝ*)) := by
    ext <;> simp [gp_ell, moebiusAct_fst, moebiusAct_snd, g_ell, p₀] <;> norm_num
  have hgp_hyp : gp_hyp = ((-2 / 3 : ℝ*), (4 / 3 : ℝ*)) := by
    ext <;> simp [gp_hyp, moebiusAct_fst, moebiusAct_snd, g_hyp, p₀] <;> norm_num
  have hne_ell1 : ¬ IsInfinitesimal (f_ell.1 - gp_ell.1) :=
    not_isInfinitesimal_of_sub_coe (r := -1 / 2) (by norm_num)
      (by rw [hgp_ell]; convert hf_ell1 using 1; push_cast; ring)
  have hne_ell2 : ¬ IsInfinitesimal (f_ell.2 - gp_ell.2) :=
    not_isInfinitesimal_of_sub_coe (r := 1 / 2) (by norm_num)
      (by rw [hgp_ell]; convert hf_ell2 using 1; push_cast; ring)
  have hne_hyp1 : ¬ IsInfinitesimal (f_hyp.1 - gp_hyp.1) :=
    not_isInfinitesimal_of_sub_coe (r := 2 / 3) (by norm_num)
      (by rw [hgp_hyp]; convert hf_hyp1 using 1; push_cast; ring)
  have hne_hyp2 : ¬ IsInfinitesimal (f_hyp.2 - gp_hyp.2) :=
    not_isInfinitesimal_of_sub_coe (r := -1 / 3) (by norm_num)
      (by rw [hgp_hyp]; convert hf_hyp2 using 1; push_cast; ring)
  refine ⟨hf_ell1, hf_ell2, hgp_ell, hne_ell1, hne_ell2, fun hc => ?_,
    hf_hyp1, hf_hyp2, hgp_hyp, hne_hyp1, hne_hyp2, fun hc => ?_⟩
  · rw [isInfinitesimallyConformalFocusAt_def] at hc
    have hi := hc.2.1.isInfinitesimal (by omega)
    rw [Hyperreal.coe_neg, Hyperreal.coe_one] at hi; exact hne_ell1 hi
  · rw [isInfinitesimallyConformalFocusAt_def] at hc
    have hi := hc.2.1.isInfinitesimal (by omega)
    rw [Hyperreal.coe_one] at hi; exact hne_hyp1 hi

/-- Sharp characterization across all point-space signatures `σ` (Proposition 6.1,
`parabolic1.tex:3609`): `SL(2, ℝ)` is infinitesimally conformal with
respect to length from focus if and only if `σ = 0`. -/
theorem isSL2InfinitesimallyConformalFocus_iff (σ σ_c σ_r : ℝ) :
    IsSL2InfinitesimallyConformalFocus σ σ_c σ_r ↔ σ = 0 := by
  rw [isSL2InfinitesimallyConformalFocus_def]
  refine ⟨fun h => by_contra fun hσ => ?_, ?_⟩
  · set ν : ℝ := if 0 < σ then (2 * (σ + 1))⁻¹ else 1
    have hν_ne : ν ≠ 0 := by
      simp only [ν]; split_ifs with hpos
      · exact inv_ne_zero (by linarith)
      · exact one_ne_zero
    have hden_pos : 0 < 1 - σ * ν ^ 2 := by
      simp only [ν]; split_ifs with hpos
      · have hle : σ * ((2 * (σ + 1))⁻¹) ^ 2 ≤ (4 : ℝ)⁻¹ := by
          rw [inv_pow, mul_inv_le_iff₀ (by positivity : 0 < (2 * (σ + 1)) ^ 2)]; nlinarith
        linarith
      · push Not at hpos; nlinarith
    set g := subgroupN' (-ν)
    have hden_g : cliffNormSq (moebiusDenom σ g (0, 1)) ≠ 0 := by
      rw [cliffNormSq_moebiusDenom]; simp [g]; linarith
    have hconf := h g (0, 1) one_pos hden_g; rw [isInfinitesimallyConformalFocusAt_def] at hconf
    have hpar := infinitesimal_conformal_focus_parabolic σ_c σ_r 0 one_pos g (by simp [g])
    rw [isInfinitesimallyConformalFocusAt_def] at hpar; obtain ⟨_, _, h2_par⟩ := hpar
    rw [Hyperreal.coe_zero] at h2_par
    have h0_snd : (moebiusAct (0 : ℝ*) (sl2ToHyperreal g) (pointToHyperreal (0, 1))).2 = 1 := by
      simp [moebiusAct_snd, g]
    have hσ_snd : (moebiusAct (σ : ℝ*) (sl2ToHyperreal g) (pointToHyperreal (0, 1))).2 =
        (((1 - σ * ν ^ 2)⁻¹ : ℝ) : ℝ*) := by
      rw [moebiusAct_snd]; simp [g, coe_pow, div_eq_inv_mul]
    have hf_sub_1 : IsInfinitesimal ((cycleFocus (σ_r : ℝ*)
        (transformCycleCoeffs (infCycle σ_c σ_r (0, 1)) (sl2ToHyperreal g))).2 - 1) := by
      have hi := h2_par.isInfinitesimal (by omega); rwa [h0_snd] at hi
    have hf_sub_σ : IsInfinitesimal ((cycleFocus (σ_r : ℝ*)
        (transformCycleCoeffs (infCycle σ_c σ_r (0, 1)) (sl2ToHyperreal g))).2 -
        (((1 - σ * ν ^ 2)⁻¹ : ℝ) : ℝ*)) := by
      have hi := hconf.2.2.isInfinitesimal (by omega); rwa [hσ_snd] at hi
    have hdiff_coe : IsInfinitesimal ((((1 - σ * ν ^ 2)⁻¹ - 1 : ℝ) : ℝ*)) := by
      convert hf_sub_1.sub hf_sub_σ using 1; push_cast; ring
    have h2 : 1 - σ * ν ^ 2 = 1 := inv_eq_one.mp (sub_eq_zero.mp
      (isInfinitesimal_coe_iff.mp hdiff_coe))
    exact (mul_ne_zero hσ (pow_ne_zero 2 hν_ne)) (by linarith)
  · rintro rfl g ⟨u₀, v₀⟩ hv₀ hden
    rw [cliffNormSq_moebiusDenom, zero_mul, sub_zero] at hden
    exact infinitesimal_conformal_focus_parabolic σ_c σ_r u₀ hv₀ g
      fun h0 => hden (by rw [h0, zero_pow two_ne_zero])

/-- Direction-independence of the infinitesimal-scale focal conformal factor along `infCycle`
points (Eq. (6.5), `parabolic1.tex:3633`): for `0 < v₀` and `u ≠ 0`,
`K = (ε u) / (v' - v₀)` satisfies `K = ε / (v₀ u) + O(ε³)` (`Θ(ε)`), so `1 / (P₀² - 2 K g₁₀ v₀ P₀)`
differs from `1 / P₀²` (independent of `u`) by `O(ε)`. -/
theorem infCycle_focal_conformal_factor_limit (σ_c σ_r u₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {u : ℝ} (hu : u ≠ 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hP : g.1 1 0 * u₀ + g.1 1 1 ≠ 0) :
    let n := infCycleN σ_c σ_r v₀
    let v_pt := (v₀ : ℝ*) + (Hyperreal.epsilon * (u : ℝ*)) ^ 2 / (2 * n) - (σ_r : ℝ*) * n / 2
    let K := (Hyperreal.epsilon * (u : ℝ*)) / (v_pt - (v₀ : ℝ*))
    let P₀ : ℝ := g.1 1 0 * u₀ + g.1 1 1
    IsBigOEps 3 (K - Hyperreal.epsilon / ((v₀ * u : ℝ) : ℝ*)) ∧
      IsSameOrderEps 1 K ∧ IsInfinitesimal K ∧
      IsBigOEps 1 (1 / ((P₀ : ℝ*) ^ 2 - 2 * K * (g.1 1 0 : ℝ*) * (v₀ : ℝ*) * (P₀ : ℝ*)) -
        ((1 / P₀ ^ 2 : ℝ) : ℝ*)) := by
  intro n v_pt K P₀
  obtain ⟨_, hv_lin, _, _, _⟩ := infCycle_parabolic_points σ_c σ_r u₀ hv₀ u
  obtain ⟨_, _, _, _, _, hn_same⟩ := infCycleN_asymptotics σ_c σ_r hv₀
  set c_u : ℝ := ((σ_c - σ_r) * u ^ 2 - σ_r) / 2
  have hdv : v_pt - (v₀ : ℝ*) = ((v₀ * u ^ 2 : ℝ) : ℝ*) + (c_u : ℝ*) * n := by
    dsimp only [v_pt, n, c_u]; rw [hv_lin]; push_cast [coe_pow]; ring
  have hdv_diff : IsBigOEps 2 ((v_pt - (v₀ : ℝ*)) - ((v₀ * u ^ 2 : ℝ) : ℝ*)) := by
    rw [hdv, add_sub_cancel_left]; exact hn_same.isBigOEps.coe_mul _
  have hvu2_pos : 0 < v₀ * u ^ 2 := mul_pos hv₀ (sq_pos_of_ne_zero hu)
  obtain ⟨hdv_ge, hdv_ne⟩ := abs_ge_half_of_sub_isInfinitesimal hvu2_pos.ne'
    (hdv_diff.isInfinitesimal (by omega))
  rw [abs_of_pos hvu2_pos] at hdv_ge
  have hK_diff : K - Hyperreal.epsilon / ((v₀ * u : ℝ) : ℝ*) =
      ((-c_u / (v₀ * u) : ℝ) : ℝ*) * ((Hyperreal.epsilon * n) / (v_pt - (v₀ : ℝ*))) := by
    dsimp only [K]; have hvu : ((v₀ * u : ℝ) : ℝ*) ≠ 0 :=
      Hyperreal.coe_ne_zero.mpr (mul_ne_zero hv₀.ne' hu)
    rw [Hyperreal.coe_div, div_mul_div_comm, div_sub_div _ _ hdv_ne hvu,
      div_eq_div_iff (mul_ne_zero hdv_ne hvu) (mul_ne_zero hvu hdv_ne), hdv]
    push_cast [coe_pow]; ring
  have hK_err : IsBigOEps 3 (K - Hyperreal.epsilon / ((v₀ * u : ℝ) : ℝ*)) := by
    rw [hK_diff]
    have hnum : IsBigOEps 3 (Hyperreal.epsilon * n) := by
      simpa using (isBigOEps_epsilon_pow 1).mul hn_same.isBigOEps
    exact (hnum.div_of_abs_ge (half_pos hvu2_pos) hdv_ge).coe_mul _
  have hK_same : IsSameOrderEps 1 K := by
    refine isSameOrderEps_of_sub_isBigOEps (m := 3) (by omega)
      (inv_ne_zero (mul_ne_zero hv₀.ne' hu)) ?_
    convert hK_err using 2; rw [Hyperreal.coe_inv, pow_one, div_eq_inv_mul]
  set D : ℝ* := (P₀ : ℝ*) ^ 2 - 2 * K * (g.1 1 0 : ℝ*) * (v₀ : ℝ*) * (P₀ : ℝ*)
  have hD_diff : IsBigOEps 1 (D - ((P₀ ^ 2 : ℝ) : ℝ*)) := by
    have heq : D - ((P₀ ^ 2 : ℝ) : ℝ*) = ((-2 * g.1 1 0 * v₀ * P₀ : ℝ) : ℝ*) * K := by
      dsimp only [D]; push_cast [coe_pow]; ring
    rw [heq]; exact hK_same.isBigOEps.coe_mul _
  have hP2_pos : 0 < P₀ ^ 2 := sq_pos_of_ne_zero hP
  obtain ⟨hD_ge, hD_ne⟩ := abs_ge_half_of_sub_isInfinitesimal hP2_pos.ne'
    (hD_diff.isInfinitesimal (by omega))
  rw [abs_of_pos hP2_pos] at hD_ge
  have hfac_eq : 1 / D - ((1 / P₀ ^ 2 : ℝ) : ℝ*) =
      ((2 * g.1 1 0 * v₀ / P₀ : ℝ) : ℝ*) * (K / D) := by
    have hP' : (P₀ : ℝ*) ≠ 0 := Hyperreal.coe_ne_zero.mpr hP
    have hsub : (P₀ : ℝ*) ^ 2 - D = 2 * K * (g.1 1 0 : ℝ*) * (v₀ : ℝ*) * (P₀ : ℝ*) := by
      dsimp only [D]; ring
    rw [Hyperreal.coe_div, Hyperreal.coe_one, coe_pow, Hyperreal.coe_div, Hyperreal.coe_mul,
      Hyperreal.coe_mul, Hyperreal.coe_ofNat]
    field_simp [hD_ne, hP']; linear_combination (P₀ : ℝ*) * hsub
  exact ⟨hK_err, hK_same, hK_same.isBigOEps.isInfinitesimal (by omega),
    by rw [hfac_eq]; exact (hK_same.isBigOEps.div_of_abs_ge (half_pos hP2_pos) hD_ge).coe_mul _⟩

/-- Dual-number multiplication as the `ε`-scale truncation of hyperreal multiplication up to
`O(ε²)` (Remark 6.2, `parabolic1.tex:3648`). -/
theorem hyperreal_dualNumber_mul_approx (u₁ v₁ u₂ v₂ : ℝ) :
    (algebraMap ℝ (DualNumber ℝ) u₁ + v₁ • DualNumber.eps) *
        (algebraMap ℝ (DualNumber ℝ) u₂ + v₂ • DualNumber.eps) =
      algebraMap ℝ (DualNumber ℝ) (u₁ * u₂) + (u₁ * v₂ + v₁ * u₂) • DualNumber.eps ∧
    IsInfinitesimal (Hyperreal.epsilon ^ 2 / Hyperreal.epsilon) ∧
    ¬ IsSameOrderEps 1 (Hyperreal.epsilon ^ 2) ∧
    IsBigOEps 2 (((u₁ : ℝ*) + Hyperreal.epsilon * (v₁ : ℝ*)) *
        ((u₂ : ℝ*) + Hyperreal.epsilon * (v₂ : ℝ*)) -
      (((u₁ * u₂ : ℝ) : ℝ*) + Hyperreal.epsilon * ((u₁ * v₂ + v₁ * u₂ : ℝ) : ℝ*))) ∧
    IsInfinitesimal ((((u₁ : ℝ*) + Hyperreal.epsilon * (v₁ : ℝ*)) *
        ((u₂ : ℝ*) + Hyperreal.epsilon * (v₂ : ℝ*)) -
      (((u₁ * u₂ : ℝ) : ℝ*) + Hyperreal.epsilon * ((u₁ * v₂ + v₁ * u₂ : ℝ) : ℝ*))) /
      Hyperreal.epsilon) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heps2 : (DualNumber.eps : DualNumber ℝ) * DualNumber.eps = 0 := by simp
    simp only [Algebra.smul_def, map_mul, map_add]
    linear_combination (algebraMap ℝ (DualNumber ℝ)) v₁ *
      (algebraMap ℝ (DualNumber ℝ)) v₂ * heps2
  · rw [sq, mul_div_cancel_right₀ _ Hyperreal.epsilon_ne_zero]; exact isInfinitesimal_epsilon
  · intro hsame; rw [isSameOrderEps_def] at hsame; obtain ⟨c₁, _, hc₁, _, hlow, _⟩ := hsame
    rw [pow_one, abs_of_pos (epsilon_pow_pos 2), sq] at hlow
    exact not_lt_of_ge (le_of_mul_le_mul_right hlow Hyperreal.epsilon_pos)
      (Hyperreal.epsilon_lt_of_pos hc₁)
  · have hid : ((u₁ : ℝ*) + Hyperreal.epsilon * (v₁ : ℝ*)) *
        ((u₂ : ℝ*) + Hyperreal.epsilon * (v₂ : ℝ*)) -
        (((u₁ * u₂ : ℝ) : ℝ*) + Hyperreal.epsilon * ((u₁ * v₂ + v₁ * u₂ : ℝ) : ℝ*)) =
        ((v₁ * v₂ : ℝ) : ℝ*) * Hyperreal.epsilon ^ 2 := by push_cast; ring
    rw [hid]; exact (isBigOEps_epsilon_pow 2).coe_mul _
  · have hid : (((u₁ : ℝ*) + Hyperreal.epsilon * (v₁ : ℝ*)) *
        ((u₂ : ℝ*) + Hyperreal.epsilon * (v₂ : ℝ*)) -
        (((u₁ * u₂ : ℝ) : ℝ*) + Hyperreal.epsilon * ((u₁ * v₂ + v₁ * u₂ : ℝ) : ℝ*))) /
        Hyperreal.epsilon = ((v₁ * v₂ : ℝ) : ℝ*) * Hyperreal.epsilon := by
      field_simp [Hyperreal.epsilon_ne_zero]; push_cast; ring
    rw [hid]; exact isInfinitesimal_epsilon.coe_mul _

end InfinitesimalConformality

end

end Papers.arxiv_math_0512416
