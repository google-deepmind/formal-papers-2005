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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_math_0512416.CycleSpaceFSCc

/-!
# Cycle Orthogonality, Inversions, and Reflections

This module formalizes §4.1 (from the orthogonality corollaries onward) and §4.2 of
Vladimir V. Kisil's *Erlangen Program at Large-1: Geometry of Invariants* (`arXiv:math/0512416`)
in Lean under standard Lean axioms:

1. **Orthogonality corollaries, zero-radius incidence, extrapolation, and ghost cycle (§4.1)**:
   - Self-orthogonal cycles and zero-radius cycles, radical of `IsCycleOrthogonal` for `σ_c ≠ 0`
     and `σ_c = 0`, and double-orthogonal `(C^⊥)^⊥` characterization in both regimes.
   - Orthogonality to a `σ`-zero-radius cycle and incidence with its `σ_c`-centre (together with a
     concrete counterexample witness for the stray `k` factor and inner-product sign typo).
   - Point-space extrapolation from orthogonality-preserving maps of `ProjCycle K` and uniqueness
     of orthogonality-preserving projective maps agreeing on zero-radius cycles.
   - The `ghostCycle` construction, common roots, polarized tangent-line theorem through the
     `σ_c`-centre, and counterexample witness for the Heaviside `χ(σ_c)` typo at `σ_c = 0`.
2. **Inversions and reflections in cycles (§4.2)**:
   - Cycle fractional-linear transformations `cycleFracAct` on `K × K` and matrix conjugation
     `cycleConjCoeffs` on `CycleCoeffs R`.
   - Orthogonality preservation, zero-radius cycle conjugation covariance, and point-cycle
     incidence covariance.
   - Reflection in the real axis, inversion-from-orthogonality with repaired sign `s = -σ_c`,
     reflection factorization via square-root cycles with repaired radicand `-σ_c det`, and
     Yaglom's parabolic inversion of the second kind decomposed into three parabolic inversions
     (with counterexample witnesses for each source sign typo).

## Main declarations

- `Papers.arxiv_math_0512416.isCycleOrthogonal_self_iff_cycleDet`,
  `Papers.arxiv_math_0512416.isCycleOrthogonal_double_perp_iff`,
  `Papers.arxiv_math_0512416.isCycleOrthogonal_zeroRadiusCycle_iff_center`,
  `Papers.arxiv_math_0512416.projCycle_intertwines_orthogonality_at`,
  `Papers.arxiv_math_0512416.projCycle_intertwines_orthogonality`,
  `Papers.arxiv_math_0512416.projCycle_map_ext_of_zeroRadiusCycle`,
  `Papers.arxiv_math_0512416.ghostCycle`, `Papers.arxiv_math_0512416.cycleFracAct`,
  `Papers.arxiv_math_0512416.ghostCycle_tangent_passes_center`,
  `Papers.arxiv_math_0512416.cycleConjCoeffs`, `Papers.arxiv_math_0512416.fscMatrix_conj_eq`,
  `Papers.arxiv_math_0512416.cycleConjCoeffs_zeroRadiusCycle`,
  `Papers.arxiv_math_0512416.isCycleOrthogonal_inversion_invariance`,
  `Papers.arxiv_math_0512416.realLineConjCycle_properties`,
  `Papers.arxiv_math_0512416.yaglomInversion2nd_eq_comp_three`.

## Source correspondence

- `parabolic1.tex`, §4.1 (Section 4.1, lines 2339–2465) and §4.2
  (Section 4.2, lines 2467–2686).

## Formalization notes

See `README.md#formalization-notes` for the concrete counterexample witnesses formalized in
this module (`errata_lemma4_5_counterexample`, `errata_prop4_9_counterexample`,
`errata_prop4_14_counterexample`, `errata_lemma4_16_counterexample`, and
`errata_prop4_17_counterexample`).
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Orthogonality Corollaries, Zero-Radius Incidence, Extrapolation & Ghost Cycle (§4.1) -/

section OrthogonalityAndGhostCycle

private lemma ker_subset_ker_iff_smul {K : Type*} [Field K] (a b : Fin 4 → K) :
    (∀ x : Fin 4 → K, (∑ i, a i * x i = 0) → ∑ i, b i * x i = 0) ↔
      ∃ r : K, b = r • a := by
  have hsingle : ∀ (f : Fin 4 → K) (k : Fin 4) (v : K),
      ∑ i, f i * Pi.single (M := fun _ => K) k v i = f k * v := fun f k v => by
    fin_cases k <;> simp [Fin.sum_univ_four]
  constructor
  · intro h
    by_cases ha : ∃ i₀ : Fin 4, a i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := ha
      refine ⟨b i₀ / a i₀, ?_⟩; ext j; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i₀
      · subst hj; exact (div_mul_cancel₀ _ hi₀).symm
      · let x : Fin 4 → K := Pi.single j (a i₀) - Pi.single i₀ (a j)
        have hax : ∑ i, a i * x i = 0 := by
          simp only [x, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsingle]; ring
        have hbx := h x hax
        simp only [x, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsingle] at hbx
        rw [div_mul_eq_mul_div, eq_div_iff hi₀]; linear_combination hbx
    · push Not at ha; refine ⟨0, ?_⟩; ext j
      have hbj := h (Pi.single j 1) (by simp [ha])
      rw [hsingle, mul_one] at hbj; simpa using hbj
  · rintro ⟨r, rfl⟩ x hx
    have hsum : ∑ i, (r • a) i * x i = r * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    rw [hsum, hx, mul_zero]

/-- Self-orthogonality of a cycle over a field of char `≠ 2` (Corollary 4.1, `parabolic1.tex:2339`)
holds iff its Clifford determinant `cycleDet` vanishes. -/
theorem isCycleOrthogonal_self_iff_cycleDet {K : Type*} [Field K] [NeZero (2 : K)]
    (σ_c s : K) (c : CycleCoeffs K) :
    IsCycleOrthogonal σ_c s c c ↔ cycleDet σ_c s c = 0 := by
  rw [isCycleOrthogonal_def, cycleInnerRe_self, mul_eq_zero]
  simp [neg_ne_zero.mpr (NeZero.ne (2 : K))]

/-- Every `k`-normalized (`k = 1`) self-orthogonal cycle with `s² = 1` (Corollary 4.1,
`parabolic1.tex:2339`) over a field of char `≠ 2` is `zeroRadiusCycle σ_c (c.l, c.n)`. -/
theorem isCycleOrthogonal_self_iff_zeroRadiusCycle {K : Type*} [Field K] [NeZero (2 : K)]
    (σ_c : K) {s : K} (hs : s ^ 2 = 1) {c : CycleCoeffs K} (hk : c.k = 1) :
    IsCycleOrthogonal σ_c s c c ↔ c = zeroRadiusCycle σ_c (c.l, c.n) := by
  rw [isCycleOrthogonal_self_iff_cycleDet, cycleDet_def, hs, hk, mul_one, mul_one]
  constructor
  · intro h; ext <;> simp [hk]; linear_combination -h
  · intro h; rw [h]; simp only [zeroRadiusCycle_l, zeroRadiusCycle_n, zeroRadiusCycle_m]; ring

/-- For `σ_c ≠ 0` and `s ≠ 0` over a field of characteristic `≠ 2`, no non-zero cycle is
`σ_c`-orthogonal to all non-zero cycles. -/
theorem isCycleOrthogonal_forall_ne_zero_iff {K : Type*} [Field K] [NeZero (2 : K)]
    {σ_c s : K} (hσ : σ_c ≠ 0) (hs : s ≠ 0) (c : CycleCoeffs K) :
    (∀ d : CycleCoeffs K, d ≠ 0 → IsCycleOrthogonal σ_c s c d) ↔ c = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hcoef : 2 * σ_c * s ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hσ) (pow_ne_zero 2 hs)
  refine ⟨fun h => ?_, fun h d _ => by subst h; rw [isCycleOrthogonal_def, cycleInnerRe_eq]; simp⟩
  have hm := h ⟨1, 0, 0, 0⟩ (fun hc => by simpa using congrArg CycleCoeffs.k hc)
  have hk := h ⟨0, 0, 0, 1⟩ (fun hc => by simpa using congrArg CycleCoeffs.m hc)
  have hl := h ⟨0, 1, 0, 0⟩ (fun hc => by simpa using congrArg CycleCoeffs.l hc)
  have hn := h ⟨0, 0, 1, 0⟩ (fun hc => by simpa using congrArg CycleCoeffs.n hc)
  rw [isCycleOrthogonal_def, cycleInnerRe_eq] at hm hk hl hn
  ext <;> simp only [CycleCoeffs.zero_k, CycleCoeffs.zero_l, CycleCoeffs.zero_n, CycleCoeffs.zero_m]
  · simpa using hk
  · exact mul_left_cancel₀ (neg_ne_zero.mpr h2) (by linear_combination hl)
  · exact mul_left_cancel₀ hcoef (by linear_combination hn)
  · simpa using hm

/-- For `σ_c = 0` over a field of characteristic `≠ 2`, the cycles orthogonal to all non-zero
cycles are precisely the scalar multiples of the real axis `realLineCycle K`. -/
theorem isCycleOrthogonal_parabolic_forall_ne_zero_iff {K : Type*} [Field K] [NeZero (2 : K)]
    (s : K) (c : CycleCoeffs K) :
    (∀ d : CycleCoeffs K, d ≠ 0 → IsCycleOrthogonal (0 : K) s c d) ↔
      ∃ r : K, c = r • realLineCycle K := by
  refine ⟨fun h => ?_, by rintro ⟨r, rfl⟩ d _; rw [isCycleOrthogonal_def, cycleInnerRe_eq]; simp⟩
  have hm : c.m = 0 := by
    simpa [isCycleOrthogonal_def, cycleInnerRe_eq] using
      h ⟨1, 0, 0, 0⟩ (fun hc => by simpa using congrArg CycleCoeffs.k hc)
  have hk : c.k = 0 := by
    simpa [isCycleOrthogonal_def, cycleInnerRe_eq] using
      h ⟨0, 0, 0, 1⟩ (fun hc => by simpa using congrArg CycleCoeffs.m hc)
  have hl : c.l = 0 := by
    have h1 := h ⟨0, 1, 0, 0⟩ (fun hc => by simpa using congrArg CycleCoeffs.l hc)
    rw [isCycleOrthogonal_def, cycleInnerRe_eq] at h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr (NeZero.ne (2 : K))) (by linear_combination h1)
  exact ⟨c.n, by ext <;> simp [hk, hl, hm]⟩

/-- Double-orthogonal characterization `(C^⊥)^⊥ = K · C` for `σ_c ≠ 0` and `s ≠ 0` over a field
of characteristic `≠ 2`. -/
theorem isCycleOrthogonal_double_perp_iff {K : Type*} [Field K] [NeZero (2 : K)]
    {σ_c s : K} (hσ : σ_c ≠ 0) (hs : s ≠ 0) (c c' : CycleCoeffs K) :
    (∀ d : CycleCoeffs K, IsCycleOrthogonal σ_c s c d → IsCycleOrthogonal σ_c s c' d) ↔
      ∃ r : K, c' = r • c := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hcoef : 2 * σ_c * s ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hσ) (pow_ne_zero 2 hs)
  let v : CycleCoeffs K → (Fin 4 → K) := fun z => ![z.m, -2 * z.l, 2 * σ_c * s ^ 2 * z.n, z.k]
  have hinter : ∀ z d : CycleCoeffs K,
      IsCycleOrthogonal σ_c s z d ↔ ∑ i : Fin 4, v z i * ![d.k, d.l, d.n, d.m] i = 0 := by
    intro z d; rw [isCycleOrthogonal_def, cycleInnerRe_eq, Fin.sum_univ_four]; dsimp [v]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    have hker : ∀ x : Fin 4 → K, (∑ i, v c i * x i = 0) → ∑ i, v c' i * x i = 0 := by
      intro x hx; let d : CycleCoeffs K := ⟨x 0, x 1, x 2, x 3⟩
      have hx_eq : ![d.k, d.l, d.n, d.m] = x := by ext i; fin_cases i <;> rfl
      rw [← hx_eq, ← hinter] at hx ⊢; exact h d hx
    obtain ⟨r, hr⟩ := (ker_subset_ker_iff_smul (v c) (v c')).mp hker
    have h0 := congrFun hr 0; have h1 := congrFun hr 1
    have h2' := congrFun hr 2; have h3 := congrFun hr 3; dsimp [v] at h0 h1 h2' h3
    refine ⟨r, ?_⟩
    ext
    · simp [h3]
    · exact mul_left_cancel₀ (neg_ne_zero.mpr h2) (by
        simp only [CycleCoeffs.smul_l, smul_eq_mul]; linear_combination h1)
    · exact mul_left_cancel₀ hcoef (by
        simp only [CycleCoeffs.smul_n, smul_eq_mul]; linear_combination h2')
    · simp [h0]
  · rintro ⟨r, rfl⟩ d hd
    rw [isCycleOrthogonal_def, cycleInnerRe_eq] at hd ⊢
    simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n, CycleCoeffs.smul_m,
      smul_eq_mul]; linear_combination r * hd

/-- Projective double-orthogonal uniqueness `(q^⊥)^⊥ = {q}` in `ProjCycle K` when `σ_c ≠ 0` and
`s ≠ 0`. -/
theorem projCycle_double_perp_eq_iff {K : Type*} [Field K] [NeZero (2 : K)]
    {σ_c s : K} (hσ : σ_c ≠ 0) (hs : s ≠ 0) (q q' : ProjCycle K) :
    (∀ d : ProjCycle K,
      IsCycleOrthogonal σ_c s q.rep d.rep → IsCycleOrthogonal σ_c s q'.rep d.rep) ↔
      q' = q := by
  refine ⟨fun h => ?_, by rintro rfl d hd; exact hd⟩
  have hall : ∀ d : CycleCoeffs K,
      IsCycleOrthogonal σ_c s q.rep d → IsCycleOrthogonal σ_c s q'.rep d := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; rw [isCycleOrthogonal_def, cycleInnerRe_eq]; simp
    · obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K d hd0
      have hmk := h (Projectivization.mk K d hd0) (by
        rw [← hu, Units.smul_def, isCycleOrthogonal_def, cycleInnerRe_eq]
        rw [isCycleOrthogonal_def, cycleInnerRe_eq] at hd
        simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
          CycleCoeffs.smul_m, smul_eq_mul]; linear_combination (u : K) * hd)
      rw [← hu, Units.smul_def, isCycleOrthogonal_def, cycleInnerRe_eq] at hmk
      rw [isCycleOrthogonal_def, cycleInnerRe_eq]
      simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
        CycleCoeffs.smul_m, smul_eq_mul] at hmk
      exact mul_left_cancel₀ (Units.ne_zero u) (by linear_combination hmk)
  obtain ⟨r, hr⟩ := (isCycleOrthogonal_double_perp_iff hσ hs q.rep q'.rep).mp hall
  have hr0 : r ≠ 0 := fun hr0 => q'.rep_ne_zero (by rw [hr0, zero_smul] at hr; exact hr)
  rw [← q'.mk_rep, ← q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 r hr0, hr.symm⟩

/-- Parabolic double-orthogonal characterization (`σ_c = 0`): over a field of characteristic `≠ 2`,
`c'` lies in `(c^⊥)^⊥` iff `(c'.k, c'.l, c'.m) = r • (c.k, c.l, c.m)` for some `r : K`, so for
`r ≠ 0` the cycles `c'` and `c` have identical real-axis roots `k u² - 2 l u + m = 0`. -/
theorem isCycleOrthogonal_parabolic_double_perp_iff {K : Type*} [Field K] [NeZero (2 : K)]
    (s : K) (c c' : CycleCoeffs K) :
    (∀ d : CycleCoeffs K, IsCycleOrthogonal (0 : K) s c d → IsCycleOrthogonal (0 : K) s c' d) ↔
      ∃ r : K, c'.k = r * c.k ∧ c'.l = r * c.l ∧ c'.m = r * c.m := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  let v : CycleCoeffs K → (Fin 4 → K) := fun z => ![z.m, -2 * z.l, 0, z.k]
  have hinter : ∀ z d : CycleCoeffs K,
      IsCycleOrthogonal (0 : K) s z d ↔ ∑ i : Fin 4, v z i * ![d.k, d.l, d.n, d.m] i = 0 := by
    intro z d; rw [isCycleOrthogonal_def, cycleInnerRe_eq, Fin.sum_univ_four]; dsimp [v]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    have hker : ∀ x : Fin 4 → K, (∑ i, v c i * x i = 0) → ∑ i, v c' i * x i = 0 := by
      intro x hx; let d : CycleCoeffs K := ⟨x 0, x 1, x 2, x 3⟩
      have hx_eq : ![d.k, d.l, d.n, d.m] = x := by ext i; fin_cases i <;> rfl
      rw [← hx_eq, ← hinter] at hx ⊢; exact h d hx
    obtain ⟨r, hr⟩ := (ker_subset_ker_iff_smul (v c) (v c')).mp hker
    have h0 := congrFun hr 0; have h1 := congrFun hr 1; have h3 := congrFun hr 3
    dsimp [v] at h0 h1 h3
    exact ⟨r, h3, mul_left_cancel₀ (neg_ne_zero.mpr h2) (by linear_combination h1), h0⟩
  · rintro ⟨r, hk', hl', hm'⟩ d hd
    rw [isCycleOrthogonal_def, cycleInnerRe_eq] at hd ⊢; rw [hk', hl', hm']
    linear_combination r * hd

/-- Real-axis root equality for cycles with proportional `(k, l, m)` components (`r ≠ 0`). -/
theorem cycleQuadric_realAxis_iff_of_proportional {K : Type*} [Field K] (σ : K)
    {c c' : CycleCoeffs K} {r : K} (hr : r ≠ 0)
    (hk : c'.k = r * c.k) (hl : c'.l = r * c.l) (hm : c'.m = r * c.m) (u : K) :
    cycleQuadric σ c' (u, 0) = 0 ↔ cycleQuadric σ c (u, 0) = 0 := by
  have hq : cycleQuadric σ c' (u, 0) = r * cycleQuadric σ c (u, 0) := by
    simp only [cycleQuadric_def, hk, hl, hm]; ring
  rw [hq, mul_eq_zero]; simp [hr]

/-- Zero-radius orthogonality criterion (Lemma 4.3,
Eq. (4.4)): for `s² = 1`, `c` is `σ_c`-orthogonal to `zeroRadiusCycle σ p` iff
`c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 + 2 * σ_c * c.n * p.2 + c.m = 0`. -/
theorem isCycleOrthogonal_zeroRadiusCycle_iff {R : Type*} [CommRing R] (σ_c σ : R) {s : R}
    (hs : s ^ 2 = 1) (c : CycleCoeffs R) (p : R × R) :
    IsCycleOrthogonal σ_c s c (zeroRadiusCycle σ p) ↔
      c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 + 2 * σ_c * c.n * p.2 + c.m = 0 := by
  rw [isCycleOrthogonal_iff_coeffs σ_c hs, zeroRadiusCycle_k, zeroRadiusCycle_l,
    zeroRadiusCycle_n, zeroRadiusCycle_m]
  constructor <;> intro h <;> linear_combination h

/-- Incidence form of zero-radius orthogonality (Lemma 4.3,
Eq. (4.4)): when `σ * σ_c ^ 2 = σ`, `c` is `σ_c`-orthogonal to
`zeroRadiusCycle σ p` iff `cycleQuadric σ c (cycleCenter σ_c (zeroRadiusCycle σ p)) = 0`. -/
theorem isCycleOrthogonal_zeroRadiusCycle_iff_center {K : Type*} [Field K] (σ_c σ : K) {s : K}
    (hs : s ^ 2 = 1) (hσσ : σ * σ_c ^ 2 = σ) (c : CycleCoeffs K) (p : K × K) :
    IsCycleOrthogonal σ_c s c (zeroRadiusCycle σ p) ↔
      cycleQuadric σ c (cycleCenter σ_c (zeroRadiusCycle σ p)) = 0 := by
  rw [isCycleOrthogonal_zeroRadiusCycle_iff σ_c σ hs, cycleCenter_zeroRadiusCycle, cycleQuadric_def]
  have hid : c.k * (p.1 ^ 2 - σ * (-σ_c * p.2) ^ 2) - 2 * c.l * p.1 -
      2 * c.n * (-σ_c * p.2) + c.m =
      c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 + 2 * σ_c * c.n * p.2 + c.m := by
    calc c.k * (p.1 ^ 2 - σ * (-σ_c * p.2) ^ 2) - 2 * c.l * p.1 - 2 * c.n * (-σ_c * p.2) + c.m
        = c.k * (p.1 ^ 2 - (σ * σ_c ^ 2) * p.2 ^ 2) - 2 * c.l * p.1 +
            2 * σ_c * c.n * p.2 + c.m := by ring
      _ = c.k * (p.1 ^ 2 - σ * p.2 ^ 2) - 2 * c.l * p.1 + 2 * σ_c * c.n * p.2 + c.m := by rw [hσσ]
  rw [hid]

/-- Counterexample witness for the zero-radius orthogonality display formula and sharpness of
`σ * σ_c ^ 2 = σ`:
1. At `σ = -1, σ_c = -1, s = 1`, `c = ⟨2, 0, 1, -2⟩`, and `p = (1, 1)`, `c` is `(-1)`-orthogonal
   to `zeroRadiusCycle (-1) (1, 1)` and passes through `cycleCenter (-1) (zeroRadiusCycle (-1) p)`,
   whereas `k * (u² * k - σ * v²) - 2 * (l * u + σ_c * n * v) + m = 12 ≠ 0`.
2. At `σ = 1, σ_c = 0, s = 1`, `c = ⟨1, 0, 0, 0⟩`, and `p = (0, 1)`, `c` passes through
   `cycleCenter 0 (zeroRadiusCycle 1 (0, 1)) = (0, 0)` while failing `0`-orthogonality (`-1 ≠ 0`).
-/
theorem errata_lemma4_5_counterexample :
    let c : CycleCoeffs ℝ := ⟨2, 0, 1, -2⟩
    let p : ℝ × ℝ := (1, 1)
    (IsCycleOrthogonal (-1 : ℝ) 1 c (zeroRadiusCycle (-1 : ℝ) p) ∧
      cycleQuadric (-1 : ℝ) c (cycleCenter (-1 : ℝ) (zeroRadiusCycle (-1 : ℝ) p)) = 0 ∧
      c.k * (p.1 ^ 2 * c.k - (-1 : ℝ) * p.2 ^ 2) -
        2 * (c.l * p.1 + (-1 : ℝ) * c.n * p.2) + c.m ≠ 0) ∧
    (cycleQuadric (1 : ℝ) ⟨1, 0, 0, 0⟩ (cycleCenter (0 : ℝ) (zeroRadiusCycle (1 : ℝ) (0, 1))) = 0 ∧
      ¬ IsCycleOrthogonal (0 : ℝ) 1 ⟨1, 0, 0, 0⟩ (zeroRadiusCycle (1 : ℝ) (0, 1))) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, ?_⟩⟩
  · rw [isCycleOrthogonal_zeroRadiusCycle_iff (-1 : ℝ) (-1 : ℝ) (by norm_num)]; norm_num
  · rw [cycleCenter_zeroRadiusCycle, cycleQuadric_def]; norm_num
  · rw [cycleCenter_zeroRadiusCycle, cycleQuadric_def]; norm_num
  · rw [isCycleOrthogonal_zeroRadiusCycle_iff (0 : ℝ) (1 : ℝ) (by norm_num)]; norm_num

/-- Well-defined `σ_c`-orthogonality relation on the projective cycle space `ProjCycle K`. -/
def IsProjCycleOrthogonal {K : Type*} [Field K] (σ_c s : K) (q q' : ProjCycle K) : Prop :=
  IsCycleOrthogonal σ_c s q.rep q'.rep

theorem isProjCycleOrthogonal_def {K : Type*} [Field K] (σ_c s : K) (q q' : ProjCycle K) :
    IsProjCycleOrthogonal σ_c s q q' ↔ IsCycleOrthogonal σ_c s q.rep q'.rep := by exact Iff.rfl

@[simp]
theorem isProjCycleOrthogonal_mk {K : Type*} [Field K] (σ_c s : K)
    {c c' : CycleCoeffs K} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    IsProjCycleOrthogonal σ_c s (Projectivization.mk K c hc) (Projectivization.mk K c' hc') ↔
      IsCycleOrthogonal σ_c s c c' := by
  rw [isProjCycleOrthogonal_def]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K c hc
  obtain ⟨v, hv⟩ := Projectivization.exists_smul_eq_mk_rep K c' hc'
  rw [← hu, ← hv, Units.smul_def, Units.smul_def, isCycleOrthogonal_def, isCycleOrthogonal_def,
    cycleInnerRe_eq, cycleInnerRe_eq]
  simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n, CycleCoeffs.smul_m,
    smul_eq_mul]
  have huv : (u : K) * (v : K) ≠ 0 := mul_ne_zero (Units.ne_zero u) (Units.ne_zero v)
  constructor
  · intro h; exact mul_left_cancel₀ huv (by linear_combination h)
  · intro h; linear_combination (u : K) * (v : K) * h

/-- Pointwise regular-point intertwining for an arbitrary orthogonality-preserving map
`T : ProjCycle K → ProjCycle K` (Proposition 4.1, Eq. (4.5)): at any `p : K × K` where
`(T [Z^σ(p.1, -σ * p.2)]).rep.k ≠ 0` (i.e., `T` does not map `Z^σ(p.1, -σ * p.2)` to `Z_∞`),
`T` maps `[Z^σ(p.1, -σ * p.2)]` to `[Z^σ((T_pt p).1, -σ * (T_pt p).2)]` and intertwines
`projCycleLocus σ` at `p`. -/
theorem projCycle_intertwines_orthogonality_at {K : Type*} [Field K] [NeZero (2 : K)]
    {σ s : K} (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1)
    (T : ProjCycle K → ProjCycle K)
    (hT : ∀ q q' : ProjCycle K,
      IsProjCycleOrthogonal σ s (T q) (T q') ↔ IsProjCycleOrthogonal σ s q q')
    (p : K × K)
    (hfin_p : (T (Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
      (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2)))).rep.k ≠ 0) :
    let T_pt : K × K → K × K := fun p =>
      cycleCenter σ
        (T (Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
          (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2)))).rep
    T (Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
        (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2))) =
      Projectivization.mk K (zeroRadiusCycle σ ((T_pt p).1, -σ * (T_pt p).2))
        (zeroRadiusCycle_ne_zero σ _) ∧
    (∀ q : ProjCycle K,
      p ∈ projCycleLocus σ q ↔ T_pt p ∈ projCycleLocus σ (T q)) := by
  intro T_pt
  have hσσ : σ * σ ^ 2 = σ := by rw [hσ, mul_one]
  set zp := Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
    (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2))
  set r := (T zp).rep
  have hzself : IsProjCycleOrthogonal σ s zp zp := by
    rw [isProjCycleOrthogonal_mk, isCycleOrthogonal_self_iff_cycleDet]
    exact cycleDet_zeroRadiusCycle σ hs _
  have hrdet : cycleDet σ s r = 0 :=
    (isCycleOrthogonal_self_iff_cycleDet σ s r).mp ((hT zp zp).mpr hzself)
  have hr_eq : r = r.k • zeroRadiusCycle σ ((T_pt p).1, -σ * (T_pt p).2) := by
    have h1 : (T_pt p).1 = r.l / r.k := by dsimp [T_pt]; rw [cycleCenter_fst]
    have h2 : -σ * (T_pt p).2 = r.n / r.k := by
      dsimp [T_pt]; rw [cycleCenter_snd]
      calc -σ * (-σ * r.n / r.k) = σ ^ 2 * r.n / r.k := by ring
        _ = r.n / r.k := by rw [hσ, one_mul]
    rw [h1, h2]; ext
    · simp
    · simp [mul_div_cancel₀ _ hfin_p]
    · simp [mul_div_cancel₀ _ hfin_p]
    · simp only [CycleCoeffs.smul_m, zeroRadiusCycle_m, smul_eq_mul]
      rw [cycleDet_def, hs, mul_one] at hrdet; field_simp [hfin_p]; linear_combination -hrdet
  have himg : T zp = Projectivization.mk K (zeroRadiusCycle σ ((T_pt p).1, -σ * (T_pt p).2))
      (zeroRadiusCycle_ne_zero σ _) := by
    conv_lhs => rw [← (T zp).mk_rep]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 r.k hfin_p, hr_eq.symm⟩
  refine ⟨himg, fun q => ?_⟩
  have hp_cent : cycleCenter σ (zeroRadiusCycle σ (p.1, -σ * p.2)) = p := by
    rw [cycleCenter_zeroRadiusCycle]; ext
    · rfl
    · dsimp; linear_combination p.2 * hσ
  have hTp_cent : cycleCenter σ (zeroRadiusCycle σ ((T_pt p).1, -σ * (T_pt p).2)) = T_pt p := by
    rw [cycleCenter_zeroRadiusCycle]; ext
    · rfl
    · dsimp; linear_combination (T_pt p).2 * hσ
  calc
    p ∈ projCycleLocus σ q ↔
        cycleQuadric σ q.rep (cycleCenter σ (zeroRadiusCycle σ (p.1, -σ * p.2))) = 0 := by
      conv_lhs => rw [← q.mk_rep, mem_projCycleLocus_iff_mk σ q.rep q.rep_ne_zero, ← hp_cent]
    _ ↔ IsProjCycleOrthogonal σ s q zp := by
      rw [← isCycleOrthogonal_zeroRadiusCycle_iff_center σ σ hs hσσ,
        ← isProjCycleOrthogonal_mk σ s q.rep_ne_zero (zeroRadiusCycle_ne_zero σ _), q.mk_rep]
    _ ↔ IsProjCycleOrthogonal σ s (T q) (T zp) := (hT q zp).symm
    _ ↔ T_pt p ∈ projCycleLocus σ (T q) := by
      conv_lhs => rw [himg, ← (T q).mk_rep]
      rw [isProjCycleOrthogonal_mk σ s (T q).rep_ne_zero (zeroRadiusCycle_ne_zero σ _),
        isCycleOrthogonal_zeroRadiusCycle_iff_center σ σ hs hσσ, hTp_cent,
        ← mem_projCycleLocus_iff_mk σ (T q).rep (T q).rep_ne_zero, (T q).mk_rep]

/-- Point-space extrapolation from orthogonality-preserving maps of `ProjCycle K` (Prop. 4.1,
Eq. (4.5)): if `σ² = 1`, `s² = 1`, and `T` preserves `IsProjCycleOrthogonal σ s` and maps
all finite zero-radius cycles to `k ≠ 0` cycles (`hfin`, excluding maps with finite poles such
as unit-cycle inversion sending `Z(0, 0)` to `Z_∞`; cf. `projCycle_intertwines_orthogonality_at`
for the unguarded regular-point version), then `T` maps zero-radius cycles to zero-radius cycles
and intertwines `projCycleLocus σ` via the total affine map `T_pt`. -/
theorem projCycle_intertwines_orthogonality {K : Type*} [Field K] [NeZero (2 : K)]
    {σ s : K} (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1)
    (T : ProjCycle K → ProjCycle K)
    (hT : ∀ q q' : ProjCycle K,
      IsProjCycleOrthogonal σ s (T q) (T q') ↔ IsProjCycleOrthogonal σ s q q')
    (hfin : ∀ p : K × K,
      (T (Projectivization.mk K (zeroRadiusCycle σ p) (zeroRadiusCycle_ne_zero σ p))).rep.k ≠ 0) :
    let T_pt : K × K → K × K := fun p =>
      cycleCenter σ
        (T (Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
          (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2)))).rep
    (∀ p : K × K,
      T (Projectivization.mk K (zeroRadiusCycle σ (p.1, -σ * p.2))
          (zeroRadiusCycle_ne_zero σ (p.1, -σ * p.2))) =
        Projectivization.mk K (zeroRadiusCycle σ ((T_pt p).1, -σ * (T_pt p).2))
          (zeroRadiusCycle_ne_zero σ _)) ∧
    (∀ (q : ProjCycle K) (p : K × K),
      p ∈ projCycleLocus σ q ↔ T_pt p ∈ projCycleLocus σ (T q)) := by
  intro T_pt
  refine ⟨fun p => (projCycle_intertwines_orthogonality_at hσ hs T hT p (hfin _)).1,
    fun q p => (projCycle_intertwines_orthogonality_at hσ hs T hT p (hfin _)).2 q⟩

private lemma cycleInnerRe_linComb (σ_c s a₁ a₂ a₃ : ℝ) (w₁ w₂ w₃ x : CycleCoeffs ℝ) :
    cycleInnerRe σ_c s (a₁ • w₁ + a₂ • w₂ + a₃ • w₃) x =
      a₁ * cycleInnerRe σ_c s w₁ x + a₂ * cycleInnerRe σ_c s w₂ x +
        a₃ * cycleInnerRe σ_c s w₃ x := by
  simp only [cycleInnerRe_eq, CycleCoeffs.add_k, CycleCoeffs.add_l, CycleCoeffs.add_n,
    CycleCoeffs.add_m, CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
    CycleCoeffs.smul_m, smul_eq_mul]; ring

private lemma unique_proj_of_three_ortho {σ_c s : ℝ} (hσ : σ_c ≠ 0) (hs : s ^ 2 = 1)
    {w₁ w₂ w₃ : CycleCoeffs ℝ}
    (hind : ∀ a₁ a₂ a₃ : ℝ, a₁ • w₁ + a₂ • w₂ + a₃ • w₃ = 0 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    {q₁ q₂ : ProjCycle ℝ}
    (h1₁ : IsCycleOrthogonal σ_c s q₁.rep w₁) (h1₂ : IsCycleOrthogonal σ_c s q₁.rep w₂)
    (h1₃ : IsCycleOrthogonal σ_c s q₁.rep w₃)
    (h2₁ : IsCycleOrthogonal σ_c s q₂.rep w₁) (h2₂ : IsCycleOrthogonal σ_c s q₂.rep w₂)
    (h2₃ : IsCycleOrthogonal σ_c s q₂.rep w₃) : q₁ = q₂ := by
  have hcoef : 2 * σ_c * s ^ 2 ≠ 0 := by rw [hs, mul_one]; exact mul_ne_zero two_ne_zero hσ
  let v : CycleCoeffs ℝ → (Fin 4 → ℝ) := fun z => ![z.m, -2 * z.l, 2 * σ_c * s ^ 2 * z.n, z.k]
  let x : CycleCoeffs ℝ → (Fin 4 → ℝ) := fun z => ![z.k, z.l, z.n, z.m]
  have hdot : ∀ z w : CycleCoeffs ℝ,
      IsCycleOrthogonal σ_c s z w ↔ ∑ i : Fin 4, v z i * x w i = 0 := fun z w => by
    rw [isCycleOrthogonal_def, cycleInnerRe_eq, Fin.sum_univ_four]; dsimp [v, x]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hv_inj : ∀ z : CycleCoeffs ℝ, v z = 0 → z = 0 := fun z hz => by
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    have h2 := congrFun hz 2; have h3 := congrFun hz 3; dsimp [v] at h0 h1 h2 h3
    ext <;> simp only [CycleCoeffs.zero_k, CycleCoeffs.zero_l, CycleCoeffs.zero_n,
      CycleCoeffs.zero_m]
    · exact h3
    · exact mul_left_cancel₀ (neg_ne_zero.mpr two_ne_zero) (by linear_combination h1)
    · exact mul_left_cancel₀ hcoef (by linear_combination h2)
    · exact h0
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, v q₁.rep i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact q₁.rep_ne_zero (hv_inj _ (funext hall))
  let r₀ : ℝ := v q₂.rep i₀ / v q₁.rep i₀
  let u : Fin 4 → ℝ := fun i => v q₂.rep i - r₀ * v q₁.rep i
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin 4, u i₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    dsimp [u, v] at h0 h1 h2 h3
    have hq_eq : q₂.rep = r₀ • q₁.rep := by
      ext
      · simp only [CycleCoeffs.smul_k, smul_eq_mul]; linear_combination h3
      · simp only [CycleCoeffs.smul_l, smul_eq_mul]
        exact mul_left_cancel₀ (neg_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0))
          (by linear_combination h1)
      · simp only [CycleCoeffs.smul_n, smul_eq_mul]
        exact mul_left_cancel₀ hcoef (by linear_combination h2)
      · simp only [CycleCoeffs.smul_m, smul_eq_mul]; linear_combination h0
    have hr₀_ne : r₀ ≠ 0 := fun h0 => q₂.rep_ne_zero (by rw [hq_eq, h0, zero_smul])
    exact hne (Eq.symm (by
      rw [← q₂.mk_rep, ← q₁.mk_rep]
      exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨Units.mk0 r₀ hr₀_ne, hq_eq.symm⟩))
  have hi_ne : i₀ ≠ i₁ := fun heq => hi₁ (by subst heq; dsimp [u, r₀]; field_simp [hi₀]; ring)
  have hcov_ex : ∀ a b : Fin 4, a ≠ b →
      ∃ j₁ j₂ : Fin 4, ∀ k : Fin 4, k = a ∨ k = b ∨ k = j₁ ∨ k = j₂ := by decide
  obtain ⟨j₁, j₂, hcov⟩ := hcov_ex i₀ i₁ hi_ne
  obtain ⟨a₁, a₂, a₃, hnz, hj₁, hj₂⟩ : ∃ a₁ a₂ a₃ : ℝ, (a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0) ∧
      a₁ * x w₁ j₁ + a₂ * x w₂ j₁ + a₃ * x w₃ j₁ = 0 ∧
      a₁ * x w₁ j₂ + a₂ * x w₂ j₂ + a₃ * x w₃ j₂ = 0 := by
    set p₁ := x w₁ j₁; set q₁' := x w₁ j₂; set p₂ := x w₂ j₁
    set q₂' := x w₂ j₂; set p₃ := x w₃ j₁; set q₃' := x w₃ j₂
    by_cases hdet : p₁ * q₂' - p₂ * q₁' ≠ 0
    · exact ⟨p₂ * q₃' - p₃ * q₂', p₃ * q₁' - p₁ * q₃', p₁ * q₂' - p₂ * q₁',
        Or.inr (Or.inr hdet), by ring, by ring⟩
    · push Not at hdet
      by_cases hp1 : p₁ ≠ 0
      · exact ⟨-p₂, p₁, 0, Or.inr (Or.inl hp1), by ring, by linear_combination hdet⟩
      · by_cases hq1 : q₁' ≠ 0
        · exact ⟨-q₂', q₁', 0, Or.inr (Or.inl hq1), by linear_combination -hdet, by ring⟩
        · push Not at hp1 hq1; exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hp1], by simp [hq1]⟩
  set w : CycleCoeffs ℝ := a₁ • w₁ + a₂ • w₂ + a₃ • w₃
  have hx_lin : ∀ k : Fin 4, x w k = a₁ * x w₁ k + a₂ * x w₂ k + a₃ * x w₃ k := fun k => by
    fin_cases k <;> simp [w, x, smul_eq_mul]
  have hw_j1 : x w j₁ = 0 := by rw [hx_lin]; exact hj₁
  have hw_j2 : x w j₂ = 0 := by rw [hx_lin]; exact hj₂
  have hw_v : ∀ (q : ProjCycle ℝ), IsCycleOrthogonal σ_c s q.rep w₁ →
      IsCycleOrthogonal σ_c s q.rep w₂ → IsCycleOrthogonal σ_c s q.rep w₃ →
      ∑ k : Fin 4, v q.rep k * x w k = 0 := fun q o1 o2 o3 => by
    rw [← hdot, isCycleOrthogonal_def, cycleInnerRe_comm, cycleInnerRe_linComb]
    rw [isCycleOrthogonal_def] at o1 o2 o3
    rw [cycleInnerRe_comm σ_c s w₁ q.rep, cycleInnerRe_comm σ_c s w₂ q.rep,
      cycleInnerRe_comm σ_c s w₃ q.rep, o1, o2, o3]; ring
  have hw_v1 := hw_v q₁ h1₁ h1₂ h1₃
  have hw_u : ∑ k : Fin 4, u k * x w k = 0 := by
    rw [show ∑ k : Fin 4, u k * x w k =
        (∑ k : Fin 4, v q₂.rep k * x w k) - r₀ * (∑ k : Fin 4, v q₁.rep k * x w k) by
      simp only [u, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum],
      hw_v q₂ h2₁ h2₂ h2₃, hw_v1, mul_zero, sub_zero]
  have hu_i0 : u i₀ = 0 := by dsimp [u, r₀]; field_simp [hi₀]; ring
  have hw_i1 : x w i₁ = 0 := by
    have hsum : ∑ k : Fin 4, u k * x w k = u i₁ * x w i₁ := Finset.sum_eq_single i₁
      (fun k _ hk => by
        rcases hcov k with rfl | rfl | rfl | rfl
        · rw [hu_i0, zero_mul]
        · exact absurd rfl hk
        · rw [hw_j1, mul_zero]
        · rw [hw_j2, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)
    rw [hsum] at hw_u; exact (mul_eq_zero.mp hw_u).resolve_left hi₁
  have hw_i0 : x w i₀ = 0 := by
    have hsum : ∑ k : Fin 4, v q₁.rep k * x w k = v q₁.rep i₀ * x w i₀ := Finset.sum_eq_single i₀
      (fun k _ hk => by
        rcases hcov k with rfl | rfl | rfl | rfl
        · exact absurd rfl hk
        · rw [hw_i1, mul_zero]
        · rw [hw_j1, mul_zero]
        · rw [hw_j2, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)
    rw [hsum] at hw_v1; exact (mul_eq_zero.mp hw_v1).resolve_left hi₀
  have hxw0 : ∀ k : Fin 4, x w k = 0 := fun k => by
    rcases hcov k with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨ha1, ha2, ha3⟩ := hind a₁ a₂ a₃ (by ext; exacts [hxw0 0, hxw0 1, hxw0 2, hxw0 3])
  rcases hnz with h | h | h <;> exact h (by assumption)

/-- Uniqueness of orthogonality-preserving projective maps from zero-radius cycles: for `σ_c ≠ 0`
and `s² = 1`, if two maps `T₁, T₂ : ProjCycle ℝ → ProjCycle ℝ` both preserve
`IsProjCycleOrthogonal σ_c s` and agree on all finite `σ_c`-zero-radius cycles, then `T₁ = T₂`. -/
theorem projCycle_map_ext_of_zeroRadiusCycle {σ_c s : ℝ} (hσ : σ_c ≠ 0) (hs : s ^ 2 = 1)
    (T₁ T₂ : ProjCycle ℝ → ProjCycle ℝ)
    (hT₁ : ∀ q q' : ProjCycle ℝ,
      IsProjCycleOrthogonal σ_c s (T₁ q) (T₁ q') ↔ IsProjCycleOrthogonal σ_c s q q')
    (hT₂ : ∀ q q' : ProjCycle ℝ,
      IsProjCycleOrthogonal σ_c s (T₂ q) (T₂ q') ↔ IsProjCycleOrthogonal σ_c s q q')
    (hZ : ∀ p : ℝ × ℝ,
      T₁ (Projectivization.mk ℝ (zeroRadiusCycle σ_c p) (zeroRadiusCycle_ne_zero σ_c p)) =
      T₂ (Projectivization.mk ℝ (zeroRadiusCycle σ_c p) (zeroRadiusCycle_ne_zero σ_c p))) :
    T₁ = T₂ := by
  have hfinZ : ∀ (z : CycleCoeffs ℝ) (hz : z ≠ 0), z.k ≠ 0 → cycleDet σ_c s z = 0 →
      T₁ (Projectivization.mk ℝ z hz) = T₂ (Projectivization.mk ℝ z hz) := fun z hz hk hdet => by
    have hsmul : z.k • zeroRadiusCycle σ_c (z.l / z.k, z.n / z.k) = z := by
      ext
      · simp
      · simp [mul_div_cancel₀ _ hk]
      · simp [mul_div_cancel₀ _ hk]
      · simp only [CycleCoeffs.smul_m, zeroRadiusCycle_m, smul_eq_mul]
        rw [cycleDet_def, hs, mul_one] at hdet; field_simp [hk]; linear_combination hdet
    rw [(Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr ⟨Units.mk0 z.k hk, hsmul⟩]; exact hZ _
  have h_of_ind : ∀ (q p₁ p₂ p₃ : ProjCycle ℝ), T₁ p₁ = T₂ p₁ → T₁ p₂ = T₂ p₂ → T₁ p₃ = T₂ p₃ →
      IsProjCycleOrthogonal σ_c s q p₁ → IsProjCycleOrthogonal σ_c s q p₂ →
      IsProjCycleOrthogonal σ_c s q p₃ →
      (∀ a₁ a₂ a₃ : ℝ, a₁ • (T₁ p₁).rep + a₂ • (T₁ p₂).rep + a₃ • (T₁ p₃).rep = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) → T₁ q = T₂ q := fun q p₁ p₂ p₃ e1 e2 e3 o1 o2 o3 hi =>
    unique_proj_of_three_ortho hσ hs hi ((hT₁ q p₁).mpr o1) ((hT₁ q p₂).mpr o2) ((hT₁ q p₃).mpr o3)
      (e1 ▸ (hT₂ q p₁).mpr o1) (e2 ▸ (hT₂ q p₂).mpr o2) (e3 ▸ (hT₂ q p₃).mpr o3)
  have h_by_three_null : ∀ (q : ProjCycle ℝ) (z₁ z₂ z₃ : CycleCoeffs ℝ),
      z₁.k ≠ 0 → z₂.k ≠ 0 → z₃.k ≠ 0 →
      cycleDet σ_c s z₁ = 0 → cycleDet σ_c s z₂ = 0 → cycleDet σ_c s z₃ = 0 →
      IsCycleOrthogonal σ_c s q.rep z₁ → IsCycleOrthogonal σ_c s q.rep z₂ →
      IsCycleOrthogonal σ_c s q.rep z₃ → ¬ IsCycleOrthogonal σ_c s z₁ z₂ →
      ¬ IsCycleOrthogonal σ_c s z₁ z₃ → ¬ IsCycleOrthogonal σ_c s z₂ z₃ → T₁ q = T₂ q := by
    intro q z₁ z₂ z₃ hk1 hk2 hk3 hd1 hd2 hd3 ho1 ho2 ho3 h12 h13 h23
    have hz1 : z₁ ≠ 0 := fun h => hk1 (by simp [h])
    have hz2 : z₂ ≠ 0 := fun h => hk2 (by simp [h])
    have hz3 : z₃ ≠ 0 := fun h => hk3 (by simp [h])
    let p₁ := Projectivization.mk ℝ z₁ hz1; let p₂ := Projectivization.mk ℝ z₂ hz2
    let p₃ := Projectivization.mk ℝ z₃ hz3
    refine h_of_ind q p₁ p₂ p₃ (hfinZ z₁ hz1 hk1 hd1) (hfinZ z₂ hz2 hk2 hd2) (hfinZ z₃ hz3 hk3 hd3)
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho1)
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho2)
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho3) fun a₁ a₂ a₃ hcomb => ?_
    set w₁ := (T₁ p₁).rep; set w₂ := (T₁ p₂).rep; set w₃ := (T₁ p₃).rep
    have hn1 : cycleInnerRe σ_c s w₁ w₁ = 0 := (hT₁ p₁ p₁).mpr
      (by rw [isProjCycleOrthogonal_mk, isCycleOrthogonal_self_iff_cycleDet]; exact hd1)
    have hn2 : cycleInnerRe σ_c s w₂ w₂ = 0 := (hT₁ p₂ p₂).mpr
      (by rw [isProjCycleOrthogonal_mk, isCycleOrthogonal_self_iff_cycleDet]; exact hd2)
    have hn3 : cycleInnerRe σ_c s w₃ w₃ = 0 := (hT₁ p₃ p₃).mpr
      (by rw [isProjCycleOrthogonal_mk, isCycleOrthogonal_self_iff_cycleDet]; exact hd3)
    have hb12 : cycleInnerRe σ_c s w₁ w₂ ≠ 0 :=
      fun h => h12 ((isProjCycleOrthogonal_mk σ_c s hz1 hz2).mp ((hT₁ p₁ p₂).mp h))
    have hb13 : cycleInnerRe σ_c s w₁ w₃ ≠ 0 :=
      fun h => h13 ((isProjCycleOrthogonal_mk σ_c s hz1 hz3).mp ((hT₁ p₁ p₃).mp h))
    have hb23 : cycleInnerRe σ_c s w₂ w₃ ≠ 0 :=
      fun h => h23 ((isProjCycleOrthogonal_mk σ_c s hz2 hz3).mp ((hT₁ p₂ p₃).mp h))
    have hpair : ∀ x, a₁ * cycleInnerRe σ_c s w₁ x + a₂ * cycleInnerRe σ_c s w₂ x +
        a₃ * cycleInnerRe σ_c s w₃ x = 0 := fun x => by
      have h := congrArg (fun z => cycleInnerRe σ_c s z x) hcomb
      rwa [cycleInnerRe_linComb, show cycleInnerRe σ_c s 0 x = 0 by simp [cycleInnerRe_eq]] at h
    have e1 := hpair w₁
    rw [hn1, cycleInnerRe_comm σ_c s w₂ w₁, cycleInnerRe_comm σ_c s w₃ w₁] at e1
    have e2 := hpair w₂; rw [hn2, cycleInnerRe_comm σ_c s w₃ w₂] at e2
    have e3 := hpair w₃; rw [hn3] at e3
    have ha1 : a₁ = 0 := (mul_eq_zero.mp (show (2 * cycleInnerRe σ_c s w₁ w₂ *
        cycleInnerRe σ_c s w₁ w₃) * a₁ = 0 by
      linear_combination cycleInnerRe σ_c s w₁ w₃ * e2 + cycleInnerRe σ_c s w₁ w₂ * e3 -
        cycleInnerRe σ_c s w₂ w₃ * e1)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hb12) hb13)
    exact ⟨ha1, (mul_eq_zero.mp (by linear_combination e3 - cycleInnerRe σ_c s w₁ w₃ * ha1)
      ).resolve_right hb23,
      (mul_eq_zero.mp (by linear_combination e2 - cycleInnerRe σ_c s w₁ w₂ * ha1)
      ).resolve_right hb23⟩
  have h_by_sep : ∀ (q : ProjCycle ℝ) (d₁ d₂ d₃ sep : CycleCoeffs ℝ)
      (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0) (hsep : sep ≠ 0),
      T₁ (Projectivization.mk ℝ d₁ hd1) = T₂ (Projectivization.mk ℝ d₁ hd1) →
      T₁ (Projectivization.mk ℝ d₂ hd2) = T₂ (Projectivization.mk ℝ d₂ hd2) →
      T₁ (Projectivization.mk ℝ d₃ hd3) = T₂ (Projectivization.mk ℝ d₃ hd3) →
      IsCycleOrthogonal σ_c s q.rep d₁ → IsCycleOrthogonal σ_c s q.rep d₂ →
      IsCycleOrthogonal σ_c s q.rep d₃ → cycleDet σ_c s d₂ ≠ 0 →
      IsCycleOrthogonal σ_c s d₁ d₂ → IsCycleOrthogonal σ_c s d₂ d₃ →
      IsCycleOrthogonal σ_c s d₁ sep → ¬ IsCycleOrthogonal σ_c s d₃ sep → T₁ q = T₂ q := by
    intro q d₁ d₂ d₃ sep hd1 hd2 hd3 hsep he1 he2 he3 ho1 ho2 ho3 hn2 h12 h23 hs1 hs3
    let p₁ := Projectivization.mk ℝ d₁ hd1; let p₂ := Projectivization.mk ℝ d₂ hd2
    let p₃ := Projectivization.mk ℝ d₃ hd3; let ps := Projectivization.mk ℝ sep hsep
    refine h_of_ind q p₁ p₂ p₃ he1 he2 he3
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho1)
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho2)
      (by rw [← q.mk_rep, isProjCycleOrthogonal_mk]; exact ho3) fun a₁ a₂ a₃ hcomb => ?_
    set w₁ := (T₁ p₁).rep; set w₂ := (T₁ p₂).rep; set w₃ := (T₁ p₃).rep; set ws := (T₁ ps).rep
    have hw12 : cycleInnerRe σ_c s w₁ w₂ = 0 :=
      (hT₁ p₁ p₂).mpr ((isProjCycleOrthogonal_mk σ_c s hd1 hd2).mpr h12)
    have hw23 : cycleInnerRe σ_c s w₂ w₃ = 0 :=
      (hT₁ p₂ p₃).mpr ((isProjCycleOrthogonal_mk σ_c s hd2 hd3).mpr h23)
    have hw22 : cycleInnerRe σ_c s w₂ w₂ ≠ 0 :=
      fun h => hn2 ((isCycleOrthogonal_self_iff_cycleDet σ_c s d₂).mp
        ((isProjCycleOrthogonal_mk σ_c s hd2 hd2).mp ((hT₁ p₂ p₂).mp h)))
    have hw1s : cycleInnerRe σ_c s w₁ ws = 0 :=
      (hT₁ p₁ ps).mpr ((isProjCycleOrthogonal_mk σ_c s hd1 hsep).mpr hs1)
    have hw3s : cycleInnerRe σ_c s w₃ ws ≠ 0 :=
      fun h => hs3 ((isProjCycleOrthogonal_mk σ_c s hd3 hsep).mp ((hT₁ p₃ ps).mp h))
    have ha2 : a₂ = 0 := by
      have h := congrArg (fun z => cycleInnerRe σ_c s z w₂) hcomb
      rw [cycleInnerRe_linComb, show cycleInnerRe σ_c s 0 w₂ = 0 by simp [cycleInnerRe_eq],
        hw12, cycleInnerRe_comm σ_c s w₃ w₂, hw23] at h
      exact (mul_eq_zero.mp (by linarith)).resolve_right hw22
    have ha3 : a₃ = 0 := by
      have h := congrArg (fun z => cycleInnerRe σ_c s z ws) hcomb
      rw [cycleInnerRe_linComb, show cycleInnerRe σ_c s 0 ws = 0 by simp [cycleInnerRe_eq],
        hw1s, ha2] at h
      exact (mul_eq_zero.mp (by linarith)).resolve_right hw3s
    rw [ha2, ha3, zero_smul, zero_smul, add_zero, add_zero] at hcomb
    exact ⟨(smul_eq_zero.mp hcomb).resolve_right (T₁ p₁).rep_ne_zero, ha2, ha3⟩
  have hStep2 : ∀ q : ProjCycle ℝ, q.rep.k ≠ 0 → cycleDet σ_c s q.rep ≠ 0 →
      (0 < σ_c ∨ 0 < cycleDet σ_c s q.rep) → T₁ q = T₂ q := by
    intro q hk hD hpos; set c := q.rep; set D := cycleDet σ_c s c
    have hD_eq : D = c.l ^ 2 - σ_c * c.n ^ 2 - c.m * c.k := by
      simp only [D, cycleDet_def, hs, mul_one]
    let d : ℝ × ℝ → CycleCoeffs ℝ := fun P =>
      ⟨c.k, c.l + P.1, c.n + P.2,
        (2 * c.l * (c.l + P.1) - 2 * σ_c * c.n * (c.n + P.2) - c.m * c.k) / c.k⟩
    have horth : ∀ P, IsCycleOrthogonal σ_c s c (d P) := fun P => by
      rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one]; dsimp [d]; field_simp [hk]; ring
    have hdet : ∀ P : ℝ × ℝ, P.1 ^ 2 - σ_c * P.2 ^ 2 = D → cycleDet σ_c s (d P) = 0 := by
      intro P hP; rw [cycleDet_def, hs, mul_one]; dsimp [d]; field_simp [hk]
      linear_combination hP - hD_eq.symm
    have hne : ∀ P Q : ℝ × ℝ, P.1 ^ 2 - σ_c * P.2 ^ 2 = D → Q.1 ^ 2 - σ_c * Q.2 ^ 2 = D →
        (P.1 - Q.1) ^ 2 - σ_c * (P.2 - Q.2) ^ 2 ≠ 0 → ¬ IsCycleOrthogonal σ_c s (d P) (d Q) := by
      intro P Q hP hQ hPQ ho; apply hPQ
      rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one] at ho
      dsimp [d] at ho; field_simp [hk] at ho; linear_combination ho + hP + hQ - 2 * hD_eq.symm
    by_cases hσpos : 0 < σ_c
    · set α := Real.sqrt σ_c; have hα : 0 < α := Real.sqrt_pos.mpr hσpos
      have hα2 : α ^ 2 = σ_c := Real.sq_sqrt hσpos.le
      let P : ℝ → ℝ × ℝ := fun t => ((t + D / t) / 2, (t - D / t) / (2 * α))
      have hcon : ∀ t : ℝ, t ≠ 0 → (P t).1 ^ 2 - σ_c * (P t).2 ^ 2 = D := fun t ht => by
        dsimp [P]; rw [← hα2]; field_simp [ht, hα.ne']; ring
      have hsep : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 → t₁ ≠ t₂ →
          ¬ IsCycleOrthogonal σ_c s (d (P t₁)) (d (P t₂)) := fun t₁ t₂ ht1 ht2 h12 =>
        hne _ _ (hcon t₁ ht1) (hcon t₂ ht2) fun h0 => by
          have hid : (((P t₁).1 - (P t₂).1) ^ 2 - σ_c * ((P t₁).2 - (P t₂).2) ^ 2) *
              (4 * α ^ 2 * t₁ ^ 2 * t₂ ^ 2) = -4 * α ^ 2 * D * t₁ * t₂ * (t₁ - t₂) ^ 2 := by
            dsimp [P]; rw [← hα2]; field_simp [ht1, ht2, hα.ne']; ring
          rw [h0, zero_mul] at hid
          exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
            (pow_ne_zero 2 hα.ne')) hD) ht1) ht2) (pow_ne_zero 2 (sub_ne_zero.mpr h12))) hid.symm
      exact h_by_three_null q (d (P 1)) (d (P 2)) (d (P 3)) hk hk hk (hdet _ (hcon 1 (by norm_num)))
        (hdet _ (hcon 2 (by norm_num))) (hdet _ (hcon 3 (by norm_num))) (horth _) (horth _)
        (horth _) (hsep 1 2 (by norm_num) (by norm_num) (by norm_num))
        (hsep 1 3 (by norm_num) (by norm_num) (by norm_num))
        (hsep 2 3 (by norm_num) (by norm_num) (by norm_num))
    · have hDpos : 0 < D := hpos.resolve_left hσpos
      have hβ : 0 < -σ_c := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hσpos) hσ)
      set β := -σ_c; set R := Real.sqrt D; have hR2 : R ^ 2 = D := Real.sq_sqrt hDpos.le
      let P : ℝ → ℝ × ℝ := fun t => (R * (1 - β * t ^ 2) / (1 + β * t ^ 2),
        R * (2 * t) / (1 + β * t ^ 2))
      have hden : ∀ t : ℝ, 0 < 1 + β * t ^ 2 := fun t => by positivity
      have hcon : ∀ t : ℝ, (P t).1 ^ 2 - σ_c * (P t).2 ^ 2 = D := fun t => by
        dsimp [P]; rw [← hR2]; field_simp [(hden t).ne']; ring
      have hsep : ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ → ¬ IsCycleOrthogonal σ_c s (d (P t₁)) (d (P t₂)) :=
        fun t₁ t₂ h12 => hne _ _ (hcon t₁) (hcon t₂) fun h0 => by
          have hid : (((P t₁).1 - (P t₂).1) ^ 2 - σ_c * ((P t₁).2 - (P t₂).2) ^ 2) *
              ((1 + β * t₁ ^ 2) ^ 2 * (1 + β * t₂ ^ 2) ^ 2) =
              4 * D * β * (t₁ - t₂) ^ 2 * (1 + β * t₁ ^ 2) * (1 + β * t₂ ^ 2) := by
            dsimp [P]; rw [← hR2]; field_simp [(hden t₁).ne', (hden t₂).ne']; ring
          rw [h0, zero_mul] at hid
          have hsq : 0 < (t₁ - t₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h12)
          have h1 := hden t₁; have h2 := hden t₂
          have : 0 < 4 * D * β * (t₁ - t₂) ^ 2 * (1 + β * t₁ ^ 2) * (1 + β * t₂ ^ 2) := by
            positivity
          linarith
      exact h_by_three_null q (d (P 0)) (d (P 1)) (d (P (-1))) hk hk hk (hdet _ (hcon 0))
        (hdet _ (hcon 1)) (hdet _ (hcon (-1))) (horth _) (horth _) (horth _)
        (hsep 0 1 (by norm_num)) (hsep 0 (-1) (by norm_num)) (hsep 1 (-1) (by norm_num))
  have hStep2_mk : ∀ (d : CycleCoeffs ℝ) (hd : d ≠ 0), d.k ≠ 0 → cycleDet σ_c s d ≠ 0 →
      (0 < σ_c ∨ 0 < cycleDet σ_c s d) →
      T₁ (Projectivization.mk ℝ d hd) = T₂ (Projectivization.mk ℝ d hd) := by
    intro d hd hk hdet hpos
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℝ d hd
    refine hStep2 _
      (by rw [← hu, Units.smul_def, CycleCoeffs.smul_k, smul_eq_mul]
          exact mul_ne_zero (Units.ne_zero u) hk)
      (by rw [← hu, Units.smul_def, cycleDet_smul]
          exact mul_ne_zero (pow_ne_zero 2 (Units.ne_zero u)) hdet)
      (hpos.imp id fun h => by
        rw [← hu, Units.smul_def, cycleDet_smul]
        exact mul_pos (sq_pos_of_ne_zero (Units.ne_zero u)) h)
  have hStep3 : ∀ q : ProjCycle ℝ, q.rep.k = 0 → (q.rep.l ≠ 0 ∨ q.rep.n ≠ 0) → T₁ q = T₂ q := by
    intro q hk hln; set c := q.rep
    by_cases hl : c.l ≠ 0
    · set x₀ := c.m / (2 * c.l); set δ := σ_c * c.n / c.l
      let R : ℝ := if 0 < σ_c then (if δ ^ 2 - σ_c = 1 then 2 else 1) else (δ ^ 2 - σ_c) / 2
      have hR : R ≠ 0 ∧ δ ^ 2 - σ_c - R ≠ 0 ∧ (0 < σ_c ∨ (0 < R ∧ 0 < δ ^ 2 - σ_c - R)) := by
        dsimp only [R]; split_ifs with hσp h1
        · exact ⟨by norm_num, by linarith, Or.inl hσp⟩
        · exact ⟨by norm_num, sub_ne_zero.mpr h1, Or.inl hσp⟩
        · have hσn : σ_c < 0 := lt_of_le_of_ne (le_of_not_gt hσp) hσ
          have hpos' : 0 < (δ ^ 2 - σ_c) / 2 := by nlinarith [sq_nonneg δ]
          exact ⟨hpos'.ne', by linarith, Or.inr ⟨hpos', by linarith⟩⟩
      let d₁ : CycleCoeffs ℝ := ⟨1, x₀, 0, x₀ ^ 2 - R⟩
      let d₂ : CycleCoeffs ℝ := ⟨1, x₀ + δ, 1, x₀ ^ 2 + 2 * x₀ * δ + R⟩
      let d₃ : CycleCoeffs ℝ := ⟨1, x₀ + 2 * δ, 2, x₀ ^ 2 + 4 * x₀ * δ + 4 * δ ^ 2 - 4 * σ_c - R⟩
      have hdet1 : cycleDet σ_c s d₁ = R := by rw [cycleDet_def, hs]; dsimp [d₁]; ring
      have hdet2 : cycleDet σ_c s d₂ = δ ^ 2 - σ_c - R := by rw [cycleDet_def, hs]; dsimp [d₂]; ring
      have hdet3 : cycleDet σ_c s d₃ = R := by rw [cycleDet_def, hs]; dsimp [d₃]; ring
      refine h_by_sep q d₁ d₂ d₃ ⟨0, 0, 1, 0⟩
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₁] at this)
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₂] at this)
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₃] at this)
        (fun h => by have := congrArg CycleCoeffs.n h; simp at this)
        (hStep2_mk d₁ _ one_ne_zero (hdet1 ▸ hR.1) (hdet1 ▸ hR.2.2.imp id And.left))
        (hStep2_mk d₂ _ one_ne_zero (hdet2 ▸ hR.2.1) (hdet2 ▸ hR.2.2.imp id And.right))
        (hStep2_mk d₃ _ one_ne_zero (hdet3 ▸ hR.1) (hdet3 ▸ hR.2.2.imp id And.left))
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk]; dsimp [d₁, x₀]
            field_simp [hl]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk]; dsimp [d₂, x₀, δ]
            field_simp [hl]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk]; dsimp [d₃, x₀, δ]
            field_simp [hl]; ring)
        (hdet2 ▸ hR.2.1)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₁, d₂]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₂, d₃]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₁]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one]; dsimp [d₃]
            simpa [mul_assoc] using mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hσ)
    · push Not at hl; have hn : c.n ≠ 0 := hln.resolve_left (not_not.mpr hl)
      set y₀ := -c.m / (2 * σ_c * c.n)
      let d₁ : CycleCoeffs ℝ := ⟨1, 0, y₀, -σ_c * y₀ ^ 2 - 1 / 2⟩
      let d₂ : CycleCoeffs ℝ := ⟨1, 1, y₀, -σ_c * y₀ ^ 2 + 1 / 2⟩
      let d₃ : CycleCoeffs ℝ := ⟨1, 2, y₀, 4 - σ_c * y₀ ^ 2 - 1 / 2⟩
      have hdet1 : cycleDet σ_c s d₁ = 1 / 2 := by rw [cycleDet_def, hs]; dsimp [d₁]; ring
      have hdet2 : cycleDet σ_c s d₂ = 1 / 2 := by rw [cycleDet_def, hs]; dsimp [d₂]; ring
      have hdet3 : cycleDet σ_c s d₃ = 1 / 2 := by rw [cycleDet_def, hs]; dsimp [d₃]; ring
      refine h_by_sep q d₁ d₂ d₃ ⟨0, 1, 0, 0⟩
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₁] at this)
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₂] at this)
        (fun h => by have := congrArg CycleCoeffs.k h; simp [d₃] at this)
        (fun h => by have := congrArg CycleCoeffs.l h; simp at this)
        (hStep2_mk d₁ _ one_ne_zero (by linarith) (Or.inr (by linarith)))
        (hStep2_mk d₂ _ one_ne_zero (by linarith) (Or.inr (by linarith)))
        (hStep2_mk d₃ _ one_ne_zero (by linarith) (Or.inr (by linarith)))
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk, hl]; dsimp [d₁, y₀]
            field_simp [hσ, hn]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk, hl]; dsimp [d₂, y₀]
            field_simp [hσ, hn]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs, mul_one, hk, hl]; dsimp [d₃, y₀]
            field_simp [hσ, hn]; ring)
        (by linarith)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₁, d₂]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₂, d₃]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₁]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₃]; norm_num)
  have hStep3_mk : ∀ (d : CycleCoeffs ℝ) (hd : d ≠ 0), d.k = 0 → (d.l ≠ 0 ∨ d.n ≠ 0) →
      T₁ (Projectivization.mk ℝ d hd) = T₂ (Projectivization.mk ℝ d hd) := fun d hd hk hln => by
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℝ d hd
    exact hStep3 _ (by rw [← hu, Units.smul_def, CycleCoeffs.smul_k, smul_eq_mul, hk, mul_zero])
      (by rw [← hu, Units.smul_def, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
              smul_eq_mul, smul_eq_mul]
          exact hln.imp (mul_ne_zero (Units.ne_zero u)) (mul_ne_zero (Units.ne_zero u)))
  funext q; set c := q.rep
  by_cases hk : c.k = 0
  · by_cases hln : c.l ≠ 0 ∨ c.n ≠ 0
    · exact hStep3 q hk hln
    · push Not at hln
      refine h_by_sep q ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 1⟩ ⟨1, 0, 0, 0⟩
        (fun h => by have := congrArg CycleCoeffs.l h; simp at this)
        (fun h => by have := congrArg CycleCoeffs.n h; simp at this)
        (fun h => by have := congrArg CycleCoeffs.l h; simp at this)
        (fun h => by have := congrArg CycleCoeffs.k h; simp at this)
        (hStep3_mk _ _ rfl (Or.inl one_ne_zero)) (hStep3_mk _ _ rfl (Or.inr one_ne_zero))
        (hStep3_mk _ _ rfl (Or.inl one_ne_zero))
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hk, hln.1, hln.2]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hk, hln.1, hln.2]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hk, hln.1, hln.2]; ring)
        (by rw [cycleDet_def, hs]; simpa using neg_ne_zero.mpr hσ)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq]; ring)
        (by rw [isCycleOrthogonal_def, cycleInnerRe_eq]; norm_num)
  · by_cases hD : cycleDet σ_c s c = 0
    · rw [← q.mk_rep]; exact hfinZ c q.rep_ne_zero hk hD
    · by_cases hpos : 0 < σ_c ∨ 0 < cycleDet σ_c s c
      · exact hStep2 q hk hD hpos
      · push Not at hpos
        have hσn : σ_c < 0 := lt_of_le_of_ne hpos.1 hσ
        have hDn : cycleDet σ_c s c < 0 := lt_of_le_of_ne hpos.2 hD
        let d₃ : CycleCoeffs ℝ :=
          ⟨c.k, c.l, c.n, (2 * c.l ^ 2 - 2 * σ_c * c.n ^ 2 - c.m * c.k) / c.k⟩
        have hdet3 : cycleDet σ_c s d₃ = -cycleDet σ_c s c := by
          rw [cycleDet_def, cycleDet_def, hs, mul_one]; dsimp [d₃]; field_simp [hk]; ring
        refine h_by_sep q ⟨0, 1, 0, 2 * c.l / c.k⟩ ⟨0, 0, 1, -2 * σ_c * c.n / c.k⟩ d₃ d₃
          (fun h => by have := congrArg CycleCoeffs.l h; simp at this)
          (fun h => by have := congrArg CycleCoeffs.n h; simp at this)
          (fun h => hk (by have := congrArg CycleCoeffs.k h; simpa [d₃] using this))
          (fun h => hk (by have := congrArg CycleCoeffs.k h; simpa [d₃] using this))
          (hStep3_mk _ _ rfl (Or.inl one_ne_zero)) (hStep3_mk _ _ rfl (Or.inr one_ne_zero))
          (hStep2_mk d₃ _ hk (by linarith) (Or.inr (by linarith)))
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; field_simp [hk]; ring)
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; field_simp [hk]; ring)
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₃]; field_simp [hk]; ring)
          (by rw [cycleDet_def, hs]; linarith)
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; ring)
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₃]; field_simp [hk]; ring)
          (by rw [isCycleOrthogonal_def, cycleInnerRe_eq, hs]; dsimp [d₃]; field_simp [hk]; ring)
          (fun h => by rw [isCycleOrthogonal_self_iff_cycleDet] at h; linarith)

/-- The ghost cycle `ĉ = (k, l, σ σ_c n, m)` associated to a cycle `c = (k, l, n, m)` for point
signature `σ` and cycle signature `σ_c`. -/
def ghostCycle {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) : CycleCoeffs R :=
  ⟨c.k, c.l, σ * σ_c * c.n, c.m⟩

theorem ghostCycle_def {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) :
    ghostCycle σ σ_c c = ⟨c.k, c.l, σ * σ_c * c.n, c.m⟩ := by rfl

@[simp] theorem ghostCycle_k {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) :
    (ghostCycle σ σ_c c).k = c.k := by rfl
@[simp] theorem ghostCycle_l {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) :
    (ghostCycle σ σ_c c).l = c.l := by rfl
@[simp] theorem ghostCycle_n {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) :
    (ghostCycle σ σ_c c).n = σ * σ_c * c.n := by rfl
@[simp] theorem ghostCycle_m {R : Type*} [CommRing R] (σ σ_c : R) (c : CycleCoeffs R) :
    (ghostCycle σ σ_c c).m = c.m := by rfl

/-- Polarized bilinear tangent-line form of a cycle `c'` in `ℝ^σ` at a point `p₀`: for `p₀` on
`cycleQuadric σ c'`, `{q | cycleTangentAt σ c' p₀ q = 0}` is the tangent line to `c'` at `p₀`. -/
def cycleTangentAt {R : Type*} [CommRing R] (σ : R) (c' : CycleCoeffs R) (p₀ q : R × R) : R :=
  c'.k * (p₀.1 * q.1 - σ * p₀.2 * q.2) - c'.l * (p₀.1 + q.1) - c'.n * (p₀.2 + q.2) + c'.m

theorem cycleTangentAt_def {R : Type*} [CommRing R] (σ : R) (c' : CycleCoeffs R) (p₀ q : R × R) :
    cycleTangentAt σ c' p₀ q =
      c'.k * (p₀.1 * q.1 - σ * p₀.2 * q.2) - c'.l * (p₀.1 + q.1) - c'.n * (p₀.2 + q.2) + c'.m
  := by rfl

@[simp] theorem cycleTangentAt_self {R : Type*} [CommRing R] (σ : R) (c' : CycleCoeffs R)
    (p₀ : R × R) : cycleTangentAt σ c' p₀ p₀ = cycleQuadric σ c' p₀ := by
  simp only [cycleTangentAt_def, cycleQuadric_def]; ring

/-- Defining invariants of `ghostCycle` (Proposition 4.2(1)): for `σ ∈ {-1, 1}`, `cycleCenter
(chiSign σ)` equals
`cycleCenter σ_c c` and `cycleDet σ 1` matches `cycleDet σ σ_c c` (repairing `χ(σ_c)` to `σ_c`);
when `σ * σ_c = 1`, `ghostCycle = c`; real-axis values and quadratic roots are preserved. -/
theorem ghostCycle_defining_properties (σ σ_c : ℝ) (c : CycleCoeffs ℝ) :
    ((σ = -1 ∨ σ = 1) →
      cycleCenter (chiSign σ) (ghostCycle σ σ_c c) = cycleCenter σ_c c ∧
      cycleDet σ 1 (ghostCycle σ σ_c c) = cycleDet σ σ_c c) ∧
    (σ * σ_c = 1 → ghostCycle σ σ_c c = c) ∧
    (∀ u : ℝ, cycleQuadric σ (ghostCycle σ σ_c c) (u, 0) = cycleQuadric σ c (u, 0)) ∧
    (∀ z : ℂ, ((ghostCycle σ σ_c c).k : ℂ) * z ^ 2 - 2 * ((ghostCycle σ σ_c c).l : ℂ) * z +
        ((ghostCycle σ σ_c c).m : ℂ) =
      (c.k : ℂ) * z ^ 2 - 2 * (c.l : ℂ) * z + (c.m : ℂ)) := by
  refine ⟨fun hσ => ⟨?_, ?_⟩, fun h1 => by ext <;> simp [h1],
    fun u => by simp [cycleQuadric_def], fun z => by simp⟩
  · rcases hσ with rfl | rfl <;> (ext <;> simp [cycleCenter_def])
  · rcases hσ with rfl | rfl <;> (simp only [cycleDet_def, ghostCycle_k, ghostCycle_l,
      ghostCycle_n, ghostCycle_m]; ring)

/-- Tangent-line characterization of `σ_c`-orthogonality (Remark 4.1):
for any field `K`, `σ, σ_c : K`, `c, c'` (`c.k ≠ 0`) with `IsCycleOrthogonal σ_c 1 c c'`, and `p₀`
on `c'` and `ghostCycle σ σ_c c`, the tangent to `c'` at `p₀` passes through `cycleCenter σ_c c`
(which equals `cycleCenter σ (ghostCycle σ σ_c c)` when `σ ^ 2 = 1`). -/
theorem ghostCycle_tangent_passes_center {K : Type*} [Field K] [NeZero (2 : K)]
    (σ σ_c : K) {c c' : CycleCoeffs K} (hk : c.k ≠ 0)
    (horth : IsCycleOrthogonal σ_c 1 c c') {p₀ : K × K}
    (hp_c' : cycleQuadric σ c' p₀ = 0)
    (hp_ghost : cycleQuadric σ (ghostCycle σ σ_c c) p₀ = 0) :
    cycleTangentAt σ c' p₀ (cycleCenter σ_c c) = 0 ∧
      (σ ^ 2 = 1 → cycleTangentAt σ c' p₀ (cycleCenter σ (ghostCycle σ σ_c c)) = 0) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [isCycleOrthogonal_iff_coeffs σ_c (one_pow 2)] at horth
  rw [cycleQuadric_def] at hp_c' hp_ghost
  simp only [ghostCycle_k, ghostCycle_l, ghostCycle_n, ghostCycle_m] at hp_ghost
  have htan : cycleTangentAt σ c' p₀ (cycleCenter σ_c c) = 0 := by
    rw [cycleTangentAt_def, cycleCenter_def]
    refine (mul_eq_zero.mp (show 2 * c.k * _ = 0 by
      field_simp [hk]; linear_combination c.k * hp_c' - c'.k * hp_ghost + horth)).resolve_left
      (mul_ne_zero h2 hk)
  refine ⟨htan, fun hσ => ?_⟩
  rwa [show cycleCenter σ (ghostCycle σ σ_c c) = cycleCenter σ_c c by
    ext <;> simp only [cycleCenter_fst, cycleCenter_snd, ghostCycle_k, ghostCycle_l, ghostCycle_n]
    rw [show -σ * (σ * σ_c * c.n) = -(σ ^ 2) * σ_c * c.n by ring, hσ]; ring]

/-- Counterexample witness for the Heaviside `χ(σ_c)` vs `σ_c` discrepancy in the ghost-cycle
conditions:
1. At `σ = -1, σ_c = 0`, `c = ⟨1, 0, 1, 0⟩`, any `k`-normalized cycle `c_hat` (`c_hat.k = 1`) with
   `(-1)`-centre `cycleCenter 0 c = (0, 0)` and determinant matching `cycleDet (-1) (chiSign 0) c`
   must equal `⟨1, 0, 0, -1⟩`, whose value at `(0, 0)` disagrees with `c`'s double root at `u = 0`.
2. At `σ = 0, σ_c = -1`, `c = ⟨1, 0, 1, 0⟩`, `c' = ⟨1, -1, 1, 2⟩`
   (`IsCycleOrthogonal (-1) 1 c c'`), and `p₀ = (0, 1)` on `c' ∩ ghostCycle 0 (-1) c`, the tangent
   line to `c'` at `p₀` passes through `cycleCenter (-1) c = (0, 1)` while missing
   `cycleCenter 0 (ghostCycle 0 (-1) c) = (0, 0)`. -/
theorem errata_prop4_9_counterexample :
    (∀ c_hat : CycleCoeffs ℝ,
      c_hat.k = 1 →
      cycleCenter (chiSign (-1)) c_hat = cycleCenter (0 : ℝ) ⟨1, 0, 1, 0⟩ →
      cycleDet (-1 : ℝ) 1 c_hat = cycleDet (-1 : ℝ) (chiSign 0) ⟨1, 0, 1, 0⟩ →
      cycleQuadric (-1 : ℝ) c_hat (0, 0) ≠ cycleQuadric (-1 : ℝ) ⟨1, 0, 1, 0⟩ (0, 0)) ∧
    (let c : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
     let c' : CycleCoeffs ℝ := ⟨1, -1, 1, 2⟩
     let p₀ : ℝ × ℝ := (0, 1)
     IsCycleOrthogonal (-1 : ℝ) 1 c c' ∧
       cycleQuadric (0 : ℝ) c' p₀ = 0 ∧
       cycleQuadric (0 : ℝ) (ghostCycle (0 : ℝ) (-1 : ℝ) c) p₀ = 0 ∧
       cycleTangentAt (0 : ℝ) c' p₀ (cycleCenter (-1 : ℝ) c) = 0 ∧
       cycleTangentAt (0 : ℝ) c' p₀
         (cycleCenter (0 : ℝ) (ghostCycle (0 : ℝ) (-1 : ℝ) c)) ≠ 0) := by
  refine ⟨fun c_hat hk hcent hdet hquad => ?_, ?_⟩
  · have hl := congrArg Prod.fst hcent; have hn := congrArg Prod.snd hcent
    simp only [chiSign_neg_one, cycleCenter_def, hk] at hl hn
    simp only [chiSign_zero, cycleDet_def, hk] at hdet
    rw [cycleQuadric_def, cycleQuadric_def] at hquad
    norm_num at hl hn hdet hquad; nlinarith
  · refine ⟨?_, by rw [cycleQuadric_def]; norm_num,
      by rw [cycleQuadric_def]; norm_num [ghostCycle_def],
      by rw [cycleTangentAt_def, cycleCenter_def]; norm_num,
      by rw [cycleTangentAt_def, cycleCenter_def]; norm_num [ghostCycle_def]⟩
    rw [isCycleOrthogonal_iff_coeffs (-1 : ℝ) (by norm_num)]; norm_num

/-- Boundary symmetry of ghost cycles when `σ * σ_c = 0` (Remark 4.2):
`ghostCycle σ σ_c c` has `n = 0`, so its `σ`-quadric is symmetric under `(u, v) ↦ (u, -v)` and
its `0`-centre lies on `v = 0`. -/
theorem ghostCycle_real_line_symmetry {K : Type*} [Field K] (σ σ_c : K) (h0 : σ * σ_c = 0)
    (c : CycleCoeffs K) (u v : K) :
    cycleQuadric σ (ghostCycle σ σ_c c) (u, -v) = cycleQuadric σ (ghostCycle σ σ_c c) (u, v) ∧
      (cycleCenter (0 : K) (ghostCycle σ σ_c c)).2 = 0 := by
  refine ⟨?_, by simp [cycleCenter_def]⟩
  simp only [cycleQuadric_def, ghostCycle_k, ghostCycle_l, ghostCycle_n, ghostCycle_m,
    h0, zero_mul]; ring

end OrthogonalityAndGhostCycle

/-! ### 2. Inversions and Reflections in Cycles (§4.2) -/

section InversionsAndReflections

/-- Numerator `(l e₀ + s n e₁)(u e₀ + v e₁) + m` of the cycle fractional-linear transformation in
`EPHClifford R σ`. -/
def cycleFracNumer {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R) (p : R × R) :
    EPHClifford R σ :=
  (c.l • e₀ R σ + (s * c.n) • e₁ R σ) * planeVec R σ p + algebraMap R (EPHClifford R σ) c.m

theorem cycleFracNumer_def {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R) (p : R × R) :
    cycleFracNumer σ s c p = (c.l • e₀ R σ + (s * c.n) • e₁ R σ) * planeVec R σ p +
      algebraMap R (EPHClifford R σ) c.m := by rfl

/-- Denominator `k (u e₀ + v e₁) - (l e₀ + s n e₁)` of the cycle fractional-linear transformation
in `EPHClifford R σ`. -/
def cycleFracDenom {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R) (p : R × R) :
    EPHClifford R σ :=
  algebraMap R (EPHClifford R σ) c.k * planeVec R σ p - (c.l • e₀ R σ + (s * c.n) • e₁ R σ)

theorem cycleFracDenom_def {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R) (p : R × R) :
    cycleFracDenom σ s c p = algebraMap R (EPHClifford R σ) c.k * planeVec R σ p -
      (c.l • e₀ R σ + (s * c.n) • e₁ R σ) := by rfl

theorem cycleFracDenom_eq_planeVec {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R)
    (p : R × R) :
    cycleFracDenom σ s c p = planeVec R σ (c.k * p.1 - c.l, c.k * p.2 - s * c.n) := by
  apply ephClifford_ext <;> simp [cycleFracDenom_def]

@[simp] theorem cliffNormSq_cycleFracDenom {R : Type*} [CommRing R] (σ s : R) (c : CycleCoeffs R)
    (p : R × R) :
    cliffNormSq (cycleFracDenom σ s c p) =
      (c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - s * c.n) ^ 2 := by
  rw [cycleFracDenom_eq_planeVec, cliffNormSq_planeVec]

/-- Clifford right quotient `cycleFracNumer / cycleFracDenom` associated to a cycle matrix. -/
def cycleFracCliff {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) :
    EPHClifford K σ :=
  cliffDiv (cycleFracNumer σ s c p) (cycleFracDenom σ s c p)

theorem cycleFracCliff_def {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) :
    cycleFracCliff σ s c p = cliffDiv (cycleFracNumer σ s c p) (cycleFracDenom σ s c p) := by rfl

@[simp] theorem cliffRe_cycleFracCliff {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K)
    (p : K × K) : cliffRe (cycleFracCliff σ s c p) = 0 := by
  simp [cycleFracCliff_def, cliffDiv_def, cliffInv_def, cycleFracNumer_def,
    cycleFracDenom_eq_planeVec]

@[simp] theorem cliffE01_cycleFracCliff {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K)
    (p : K × K) : cliffE01 (cycleFracCliff σ s c p) = 0 := by
  simp [cycleFracCliff_def, cliffDiv_def, cliffInv_def, cycleFracNumer_def,
    cycleFracDenom_eq_planeVec]

/-- Fractional-linear action `(u, v) ↦ C^s_σ(u, v)` (Eq. (4.7),
Definition 4.2). -/
def cycleFracAct {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) : K × K :=
  (cliffE0 (cycleFracCliff σ s c p), cliffE1 (cycleFracCliff σ s c p))

theorem cycleFracAct_def {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) :
    cycleFracAct σ s c p = (cliffE0 (cycleFracCliff σ s c p), cliffE1 (cycleFracCliff σ s c p))
  := by rfl

@[simp] theorem planeVec_cycleFracAct {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K)
    (p : K × K) : planeVec K σ (cycleFracAct σ s c p) = cycleFracCliff σ s c p := by
  apply ephClifford_ext <;> simp [cycleFracAct_def]

theorem cycleFracAct_fst {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) :
    (cycleFracAct σ s c p).1 =
      ((-(-c.l * p.1 + σ * s * c.n * p.2 + c.m) * (c.k * p.1 - c.l) -
          σ * (c.l * p.2 - s * c.n * p.1) * (c.k * p.2 - s * c.n)) /
        ((c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - s * c.n) ^ 2)) := by
  simp [cycleFracAct_def, cycleFracCliff_def, cliffDiv_def, cliffInv_def,
    cycleFracDenom_eq_planeVec, cycleFracNumer_def, div_eq_inv_mul, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff]; ring

theorem cycleFracAct_snd {K : Type*} [Field K] (σ s : K) (c : CycleCoeffs K) (p : K × K) :
    (cycleFracAct σ s c p).2 =
      ((-(-c.l * p.1 + σ * s * c.n * p.2 + c.m) * (c.k * p.2 - s * c.n) -
          (c.l * p.2 - s * c.n * p.1) * (c.k * p.1 - c.l)) /
        ((c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - s * c.n) ^ 2)) := by
  simp [cycleFracAct_def, cycleFracCliff_def, cliffDiv_def, cliffInv_def,
    cycleFracDenom_eq_planeVec, cycleFracNumer_def, div_eq_inv_mul, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff]; ring

/-- Polynomial cycle parameters representing matrix conjugation
`C₁^{s₁}_{σ_c} C^s_{σ_c} C₁^{s₁}_{σ_c}` (Definition 4.2,
Eq. (4.8), Definition 4.2(1),
Definition 4.2(2)). -/
def cycleConjCoeffs {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    CycleCoeffs R :=
  let P := -c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n
  let Q := c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2
  { k := 2 * P * c₁.k + Q * c.k + c₁.k ^ 2 * c.m
    l := 2 * P * c₁.l + (Q - c₁.m * c₁.k) * c.l + (c₁.m * c.k + c.m * c₁.k) * c₁.l
    n := s * (2 * P * (s₁ * c₁.n) + (Q - c₁.m * c₁.k) * (s * c.n) +
      (c₁.m * c.k + c.m * c₁.k) * (s₁ * c₁.n))
    m := 2 * P * c₁.m + Q * c.m + c₁.m ^ 2 * c.k }

theorem cycleConjCoeffs_def {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    cycleConjCoeffs σ_c s₁ s c₁ c =
      let P := -c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n
      let Q := c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2
      { k := 2 * P * c₁.k + Q * c.k + c₁.k ^ 2 * c.m
        l := 2 * P * c₁.l + (Q - c₁.m * c₁.k) * c.l + (c₁.m * c.k + c.m * c₁.k) * c₁.l
        n := s * (2 * P * (s₁ * c₁.n) + (Q - c₁.m * c₁.k) * (s * c.n) +
          (c₁.m * c.k + c.m * c₁.k) * (s₁ * c₁.n))
        m := 2 * P * c₁.m + Q * c.m + c₁.m ^ 2 * c.k } := by rfl

@[simp] theorem cycleConjCoeffs_k {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    (cycleConjCoeffs σ_c s₁ s c₁ c).k = 2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * c₁.k +
      (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2) * c.k + c₁.k ^ 2 * c.m := by rfl

@[simp] theorem cycleConjCoeffs_l {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    (cycleConjCoeffs σ_c s₁ s c₁ c).l = 2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * c₁.l +
      (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2 - c₁.m * c₁.k) * c.l +
      (c₁.m * c.k + c.m * c₁.k) * c₁.l := by rfl

@[simp] theorem cycleConjCoeffs_n {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    (cycleConjCoeffs σ_c s₁ s c₁ c).n =
      s * (2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * (s₁ * c₁.n) +
        (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2 - c₁.m * c₁.k) * (s * c.n) +
        (c₁.m * c.k + c.m * c₁.k) * (s₁ * c₁.n)) := by rfl

@[simp] theorem cycleConjCoeffs_m {R : Type*} [CommRing R] (σ_c s₁ s : R) (c₁ c : CycleCoeffs R) :
    (cycleConjCoeffs σ_c s₁ s c₁ c).m = 2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * c₁.m +
      (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2) * c.m + c₁.m ^ 2 * c.k := by rfl

@[simp] theorem cycleConjCoeffs_smul_right {R : Type*} [CommRing R] (σ_c s₁ s r : R)
    (c₁ c : CycleCoeffs R) :
    cycleConjCoeffs σ_c s₁ s c₁ (r • c) = r • cycleConjCoeffs σ_c s₁ s c₁ c := by
  ext <;> simp [smul_eq_mul] <;> ring

@[simp] theorem cycleConjCoeffs_smul_left {R : Type*} [CommRing R] (σ_c s₁ s r : R)
    (c₁ c : CycleCoeffs R) :
    cycleConjCoeffs σ_c s₁ s (r • c₁) c = (r ^ 2) • cycleConjCoeffs σ_c s₁ s c₁ c := by
  ext <;> simp [smul_eq_mul] <;> ring

/-- FSCc matrix conjugation identity (Eq. (4.8)): when `s² = 1`,
`fscMatrix σ_c s₁ c₁ * fscMatrix σ_c s c * fscMatrix σ_c s₁ c₁` equals
`fscMatrix σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c)`. -/
theorem fscMatrix_conj_eq {R : Type*} [CommRing R] (σ_c s₁ : R) {s : R} (hs : s ^ 2 = 1)
    (c₁ c : CycleCoeffs R) :
    fscMatrix σ_c s₁ c₁ * fscMatrix σ_c s c * fscMatrix σ_c s₁ c₁ =
      fscMatrix σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
  · apply ephClifford_ext <;> simp [fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -(2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * (s₁ * c₁.n) +
        (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2 - c₁.m * c₁.k) * (s * c.n) +
        (c₁.m * c.k + c.m * c₁.k) * (s₁ * c₁.n)) * hs
  · apply ephClifford_ext <;> simp [fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · apply ephClifford_ext <;> simp [fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · apply ephClifford_ext <;> simp [fscMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (2 * (-c.l * c₁.l + σ_c * s * s₁ * c.n * c₁.n) * (s₁ * c₁.n) +
        (c₁.l ^ 2 - σ_c * s₁ ^ 2 * c₁.n ^ 2 - c₁.m * c₁.k) * (s * c.n) +
        (c₁.m * c.k + c.m * c₁.k) * (s₁ * c₁.n)) * hs

/-- Projective involution of cycle conjugation (Eq. (4.8)): iterating twice
with `s² = 1` multiplies `c` by `cycleDet σ_c s₁ c₁ ^ 2`. -/
theorem cycleConjCoeffs_conj_self {R : Type*} [CommRing R] [IsDomain R] (σ_c s₁ : R) {s : R}
    (hs : s ^ 2 = 1) (c₁ c : CycleCoeffs R) :
    cycleConjCoeffs σ_c s₁ s c₁ (cycleConjCoeffs σ_c s₁ s c₁ c) =
      (cycleDet σ_c s₁ c₁ ^ 2) • c := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> (ext <;> simp [cycleDet_def, smul_eq_mul] <;> ring)

/-- Cycle conjugation scales `cycleInnerRe` by `cycleDet σ_c s₁ c₁ ^ 2` when `s² = 1`. -/
theorem cycleInnerRe_cycleConjCoeffs {R : Type*} [CommRing R] [IsDomain R] (σ_c s₁ : R) {s : R}
    (hs : s ^ 2 = 1) (c₁ c c' : CycleCoeffs R) :
    cycleInnerRe σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c) (cycleConjCoeffs σ_c s₁ s c₁ c') =
      cycleDet σ_c s₁ c₁ ^ 2 * cycleInnerRe σ_c s c c' := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    (simp only [cycleInnerRe_eq, cycleDet_def, cycleConjCoeffs_k, cycleConjCoeffs_l,
      cycleConjCoeffs_n, cycleConjCoeffs_m]; ring)

/-- Lemma 4.4(1): non-degenerate cycle conjugation preserves
`IsCycleOrthogonal` (Definition 4.2(1)). -/
theorem isCycleOrthogonal_cycleConjCoeffs_iff {R : Type*} [CommRing R] [IsDomain R]
    (σ_c s₁ : R) {s : R} (hs : s ^ 2 = 1) {c₁ : CycleCoeffs R}
    (hdet : cycleDet σ_c s₁ c₁ ≠ 0) (c c' : CycleCoeffs R) :
    IsCycleOrthogonal σ_c s (cycleConjCoeffs σ_c s₁ s c₁ c) (cycleConjCoeffs σ_c s₁ s c₁ c') ↔
      IsCycleOrthogonal σ_c s c c' := by
  rw [isCycleOrthogonal_def, isCycleOrthogonal_def, cycleInnerRe_cycleConjCoeffs σ_c s₁ hs,
    mul_eq_zero]; simp [pow_ne_zero 2 hdet]

/-- Lemma 4.4(2): conjugating `zeroRadiusCycle σ p` (sign `s₁`)
by `c` (sign `s₂`) gives `D • zeroRadiusCycle σ (cycleFracAct σ (s₁ * s₂) c p)` (`s₁²=s₂²=1`). -/
theorem cycleConjCoeffs_zeroRadiusCycle {K : Type*} [Field K] (σ : K) {s₁ s₂ : K}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (c : CycleCoeffs K) (p : K × K)
    (hden : cliffNormSq (cycleFracDenom σ (s₁ * s₂) c p) ≠ 0) :
    cycleConjCoeffs σ s₂ s₁ c (zeroRadiusCycle σ p) =
      cliffNormSq (cycleFracDenom σ (s₁ * s₂) c p) •
        zeroRadiusCycle σ (cycleFracAct σ (s₁ * s₂) c p) := by
  set D : K := (c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - (s₁ * s₂) * c.n) ^ 2 with hD_def
  have hD_ne : D ≠ 0 := by rwa [cliffNormSq_cycleFracDenom] at hden
  rw [cliffNormSq_cycleFracDenom, ← hD_def]
  rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;>
    (ext <;> simp only [cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n,
      cycleConjCoeffs_m, zeroRadiusCycle_k, zeroRadiusCycle_l, zeroRadiusCycle_n,
      zeroRadiusCycle_m, CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
      CycleCoeffs.smul_m, smul_eq_mul, cycleFracAct_fst, cycleFracAct_snd, ← hD_def] <;>
      field_simp [hD_ne] <;> (try simp only [hD_def]) <;> ring)

/-- Matrix form of the zero-radius cycle conjugation covariance. -/
theorem fscMatrix_conj_zeroRadiusCycle {K : Type*} [Field K] (σ : K) {s₁ s₂ : K}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (c : CycleCoeffs K) (p : K × K)
    (hden : cliffNormSq (cycleFracDenom σ (s₁ * s₂) c p) ≠ 0) :
    fscMatrix σ s₂ c * fscMatrix σ s₁ (zeroRadiusCycle σ p) * fscMatrix σ s₂ c =
      cliffNormSq (cycleFracDenom σ (s₁ * s₂) c p) •
        fscMatrix σ s₁ (zeroRadiusCycle σ (cycleFracAct σ (s₁ * s₂) c p)) := by
  rw [fscMatrix_conj_eq σ s₂ hs₁, cycleConjCoeffs_zeroRadiusCycle σ hs₁ hs₂ c p hden,
    fscMatrix_smul]

private lemma isCycleOrthogonal_smul_right_iff {R : Type*} [CommRing R] [IsDomain R]
    (σ_c s : R) {r : R} (hr : r ≠ 0) (c c' : CycleCoeffs R) :
    IsCycleOrthogonal σ_c s c (r • c') ↔ IsCycleOrthogonal σ_c s c c' := by
  rw [isCycleOrthogonal_def, isCycleOrthogonal_def, cycleInnerRe_eq, cycleInnerRe_eq]
  simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n, CycleCoeffs.smul_m,
    smul_eq_mul]
  exact ⟨fun h => mul_left_cancel₀ hr (by linear_combination h),
    fun h => by linear_combination r * h⟩

/-- Lemma 4.4(3): point-cycle incidence covariance between
`cycleConjCoeffs` and `cycleFracAct` (`σ² = 1`, `s₁² = 1`, `s² = 1`, `cycleDet σ s₁ c₁ ≠ 0`). -/
theorem cycleQuadric_cycleConjCoeffs_iff {K : Type*} [Field K] {σ s₁ s : K}
    (hσ : σ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs : s ^ 2 = 1) {c₁ : CycleCoeffs K}
    (hdet : cycleDet σ s₁ c₁ ≠ 0) (c : CycleCoeffs K) (p : K × K)
    (hden : cliffNormSq (cycleFracDenom σ (-σ * s * s₁) c₁ p) ≠ 0) :
    cycleQuadric σ c p = 0 ↔
      cycleQuadric σ (cycleConjCoeffs σ s₁ s c₁ c) (cycleFracAct σ (-σ * s * s₁) c₁ p) = 0 := by
  have hσσ : σ * σ ^ 2 = σ := by rw [hσ, mul_one]
  have hp_cent : cycleCenter σ (zeroRadiusCycle σ (p.1, -σ * p.2)) = p := by
    rw [cycleCenter_zeroRadiusCycle]; ext
    · rfl
    · dsimp; linear_combination p.2 * hσ
  have hD_eq : (c₁.k * p.1 - c₁.l) ^ 2 - σ * (c₁.k * (-σ * p.2) - (s * s₁) * c₁.n) ^ 2 =
      (c₁.k * p.1 - c₁.l) ^ 2 - σ * (c₁.k * p.2 - (-σ * s * s₁) * c₁.n) ^ 2 := by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  have hden' : cliffNormSq (cycleFracDenom σ (s * s₁) c₁ (p.1, -σ * p.2)) ≠ 0 := by
    rwa [cliffNormSq_cycleFracDenom, hD_eq, ← cliffNormSq_cycleFracDenom]
  have hcent_img :
      cycleCenter σ (zeroRadiusCycle σ (cycleFracAct σ (s * s₁) c₁ (p.1, -σ * p.2))) =
        cycleFracAct σ (-σ * s * s₁) c₁ p := by
    rw [cycleCenter_zeroRadiusCycle]; ext <;> dsimp
    · rw [cycleFracAct_fst, cycleFracAct_fst, hD_eq]; congr 1
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
    · rw [cycleFracAct_snd, cycleFracAct_snd, hD_eq, ← neg_mul_eq_neg_mul, ← mul_div_assoc]
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  calc
    cycleQuadric σ c p = 0 ↔ IsCycleOrthogonal σ s c (zeroRadiusCycle σ (p.1, -σ * p.2)) := by
      conv_lhs => rw [← hp_cent]
      exact (isCycleOrthogonal_zeroRadiusCycle_iff_center σ σ hs hσσ c (p.1, -σ * p.2)).symm
    _ ↔ IsCycleOrthogonal σ s (cycleConjCoeffs σ s₁ s c₁ c)
          (cycleConjCoeffs σ s₁ s c₁ (zeroRadiusCycle σ (p.1, -σ * p.2))) :=
      (isCycleOrthogonal_cycleConjCoeffs_iff σ s₁ hs hdet c _).symm
    _ ↔ IsCycleOrthogonal σ s (cycleConjCoeffs σ s₁ s c₁ c)
          (zeroRadiusCycle σ (cycleFracAct σ (s * s₁) c₁ (p.1, -σ * p.2))) := by
      rw [cycleConjCoeffs_zeroRadiusCycle σ hs hs₁ c₁ (p.1, -σ * p.2) hden',
        isCycleOrthogonal_smul_right_iff σ s hden']
    _ ↔ cycleQuadric σ (cycleConjCoeffs σ s₁ s c₁ c) (cycleFracAct σ (-σ * s * s₁) c₁ p) = 0 := by
      rw [isCycleOrthogonal_zeroRadiusCycle_iff_center σ σ hs hσσ, hcent_img]

/-- Reflection in the real axis `v = 0` (Remark 4.3): conjugating `c` by
`realLineCycle K` gives `(-σ_c s₁²) • ⟨c.k, c.l, -c.n, c.m⟩` (`s² = 1`), and point action
`cycleFracAct σ s (realLineCycle K) (u, v)` is `(u, -v)` (`σ ≠ 0`, `s ≠ 0`). -/
theorem realLineCycle_reflection {K : Type*} [Field K] (σ_c : K) {σ s₁ s : K}
    (hσ : σ ≠ 0) (hs : s ^ 2 = 1) (c : CycleCoeffs K) (u v : K) :
    cycleConjCoeffs σ_c s₁ s (realLineCycle K) c =
        (-σ_c * s₁ ^ 2) • ⟨c.k, c.l, -c.n, c.m⟩ ∧
      cycleFracAct σ s (realLineCycle K) (u, v) = (u, -v) := by
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  refine ⟨?_, ?_⟩
  · ext <;> simp; linear_combination σ_c * s₁ ^ 2 * c.n * hs
  · ext
    · rw [cycleFracAct_fst]; simp; field_simp [hσ, hs_ne]
    · rw [cycleFracAct_snd]; simp; field_simp [hσ, hs_ne]

/-- Master algebraic covariance identity for cycle inversion with repaired sign `s = -σ_c`: for
every field `K`, every `σ, σ_c : K`, every pair of cycles `c, c' : CycleCoeffs K`, and every point
`p : K × K` with `D = cliffNormSq (cycleFracDenom σ (-σ_c) c p) ≠ 0`,
`D * cycleQuadric σ c' (cycleFracAct σ (-σ_c) c p) =
  cycleDet σ (-σ_c) c * cycleQuadric σ c' p +
    cycleQuadric σ (ghostCycle σ σ_c c) p * cycleInnerRe σ_c 1 c c'`. -/
theorem cycleQuadric_cycleFracAct_master_identity {K : Type*} [Field K] (σ σ_c : K)
    (c c' : CycleCoeffs K) (p : K × K)
    (hden : cliffNormSq (cycleFracDenom σ (-σ_c) c p) ≠ 0) :
    cliffNormSq (cycleFracDenom σ (-σ_c) c p) *
        cycleQuadric σ c' (cycleFracAct σ (-σ_c) c p) =
      cycleDet σ (-σ_c) c * cycleQuadric σ c' p +
        cycleQuadric σ (ghostCycle σ σ_c c) p * cycleInnerRe σ_c 1 c c' := by
  set D : K := (c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - -σ_c * c.n) ^ 2 with hD_def
  have hD_ne : D ≠ 0 := by rwa [cliffNormSq_cycleFracDenom] at hden
  rw [cliffNormSq_cycleFracDenom, ← hD_def, cycleQuadric_def σ c' (cycleFracAct σ (-σ_c) c p),
    cycleFracAct_fst, cycleFracAct_snd, ← hD_def, cycleDet_def, cycleQuadric_def σ c' p,
    cycleQuadric_def σ _ p, cycleInnerRe_eq]
  simp only [ghostCycle_k, ghostCycle_l, ghostCycle_n, ghostCycle_m]
  field_simp [hD_ne]; simp only [hD_def]; ring

/-- Proposition 4.3 (Eq. (4.9),
Definition 4.2(1)): repaired inversion-from-orthogonality with `s = -σ_c`; if
`IsCycleOrthogonal σ_c 1 c c'`, then `c'` is preserved by `cycleFracAct σ (-σ_c) c` away from the
singularity, and conversely if a point of `c'` outside `ghostCycle` has its image on `c'`. -/
theorem isCycleOrthogonal_inversion_invariance {K : Type*} [Field K] (σ σ_c : K)
    (c c' : CycleCoeffs K) :
    (IsCycleOrthogonal σ_c 1 c c' →
      ∀ p : K × K, cliffNormSq (cycleFracDenom σ (-σ_c) c p) ≠ 0 →
        cycleQuadric σ c' p = 0 →
        cycleQuadric σ c' (cycleFracAct σ (-σ_c) c p) = 0) ∧
    (∀ p : K × K, cliffNormSq (cycleFracDenom σ (-σ_c) c p) ≠ 0 →
      cycleQuadric σ c' p = 0 →
      cycleQuadric σ (ghostCycle σ σ_c c) p ≠ 0 →
      cycleQuadric σ c' (cycleFracAct σ (-σ_c) c p) = 0 →
      IsCycleOrthogonal σ_c 1 c c') := by
  refine ⟨fun horth p hden hp => ?_, fun p hden hp hghost himg => ?_⟩
  · have hm := cycleQuadric_cycleFracAct_master_identity σ σ_c c c' p hden
    rw [isCycleOrthogonal_def] at horth; rw [hp, horth, mul_zero, mul_zero, add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hden
  · have hm := cycleQuadric_cycleFracAct_master_identity σ σ_c c c' p hden
    rw [hp, himg, mul_zero, mul_zero, zero_add] at hm; rw [isCycleOrthogonal_def]
    exact (mul_eq_zero.mp hm.symm).resolve_left hghost

/-- Every point on `ghostCycle σ σ_c c` with nonzero denominator is a fixed point of the cycle
inversion `cycleFracAct σ (-σ_c) c`. -/
theorem cycleFracAct_fixed_of_ghostCycle {K : Type*} [Field K] (σ σ_c : K)
    (c : CycleCoeffs K) (p : K × K)
    (hden : cliffNormSq (cycleFracDenom σ (-σ_c) c p) ≠ 0)
    (hghost : cycleQuadric σ (ghostCycle σ σ_c c) p = 0) :
    cycleFracAct σ (-σ_c) c p = p := by
  set D : K := (c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - -σ_c * c.n) ^ 2
  have hD_ne : D ≠ 0 := by rwa [cliffNormSq_cycleFracDenom] at hden
  rw [cycleQuadric_def] at hghost
  simp only [ghostCycle_k, ghostCycle_l, ghostCycle_n, ghostCycle_m] at hghost; ext
  · rw [cycleFracAct_fst]; change _ / D = p.1; rw [div_eq_iff hD_ne]
    simp only [D]; linear_combination (c.l - c.k * p.1) * hghost
  · rw [cycleFracAct_snd]; change _ / D = p.2; rw [div_eq_iff hD_ne]
    simp only [D]; linear_combination (-σ_c * c.n - c.k * p.2) * hghost

/-- Counterexample witness for the inversion sign `s = +1` vs `s = -σ_c` at `σ = 1, σ_c = 1`:
for `c = ⟨1, 0, 1, 2⟩` and `c' = ⟨1, 0, 1, -4⟩`, `IsCycleOrthogonal 1 1 c c'` holds and `p = (2, 0)`
lies on `c'`; its `-σ_c`-image `cycleFracAct 1 (-1) c p = (-4/3, -2/3)` lies on `c'`, whereas
`cycleFracAct 1 1 c p = (-4/3, 2/3)` fails `cycleQuadric 1 c' = 0` (`-8/3 ≠ 0`). -/
theorem errata_prop4_14_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, 2⟩
    let c' : CycleCoeffs ℝ := ⟨1, 0, 1, -4⟩
    let p : ℝ × ℝ := (2, 0)
    IsCycleOrthogonal (1 : ℝ) 1 c c' ∧
      cycleQuadric (1 : ℝ) c' p = 0 ∧
      cliffNormSq (cycleFracDenom (1 : ℝ) (-1 : ℝ) c p) ≠ 0 ∧
      cliffNormSq (cycleFracDenom (1 : ℝ) (1 : ℝ) c p) ≠ 0 ∧
      cycleQuadric (1 : ℝ) c' (cycleFracAct (1 : ℝ) (-1 : ℝ) c p) = 0 ∧
      cycleQuadric (1 : ℝ) c' (cycleFracAct (1 : ℝ) (1 : ℝ) c p) ≠ 0 := by
  refine ⟨by rw [isCycleOrthogonal_iff_coeffs (1 : ℝ) (by norm_num)]; norm_num,
    by rw [cycleQuadric_def]; norm_num, by rw [cliffNormSq_cycleFracDenom]; norm_num,
    by rw [cliffNormSq_cycleFracDenom]; norm_num,
    by rw [cycleQuadric_def, cycleFracAct_fst, cycleFracAct_snd]; norm_num,
    by rw [cycleQuadric_def, cycleFracAct_fst, cycleFracAct_snd]; norm_num⟩

/-- Proposition 4.4 (Definition 4.2(2)): reflection of a zero-radius cycle in a
cycle (`c' R (c' z c') R c'` when `cycleConjCoeffs σ_c s s c' (realLineCycle K) = r • c`) equals
`cycleConjCoeffs σ_c s s c z` up to `r ^ 2`. -/
theorem reflection_eq_cycleConjCoeffs_of_realLine {K : Type*} [Field K] (σ_c : K) {s : K}
    (hs : s ^ 2 = 1) {c' c : CycleCoeffs K} {r : K}
    (hc' : cycleConjCoeffs σ_c s s c' (realLineCycle K) = r • c) (z : CycleCoeffs K) :
    cycleConjCoeffs σ_c s s c'
        (cycleConjCoeffs σ_c s s (realLineCycle K) (cycleConjCoeffs σ_c s s c' z)) =
      (r ^ 2) • cycleConjCoeffs σ_c s s c z := by
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  apply fscMatrix_injective σ_c hs_ne
  rw [← fscMatrix_conj_eq σ_c s hs, ← fscMatrix_conj_eq σ_c s hs, ← fscMatrix_conj_eq σ_c s hs,
    fscMatrix_smul, ← fscMatrix_conj_eq σ_c s hs]
  have hmat : fscMatrix σ_c s c' * fscMatrix σ_c s (realLineCycle K) * fscMatrix σ_c s c' =
      r • fscMatrix σ_c s c := by rw [fscMatrix_conj_eq σ_c s hs, hc', fscMatrix_smul]
  have hassoc : ∀ A B Z : Matrix (Fin 2) (Fin 2) (EPHClifford K σ_c),
      A * (B * (A * Z * A) * B) * A = (A * B * A) * Z * (A * B * A) := fun A B Z => by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hmat, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq]

/-- Conjugating cycle `c_pm = (k, l, n + sign * √(-σ_c det_{σ_c}(c)), m)`
(Lemma 4.5) with repaired radicand `-σ_c * cycleDet σ_c 1 c`. -/
noncomputable def realLineConjCycle (σ_c sign : ℝ) (c : CycleCoeffs ℝ) : CycleCoeffs ℝ :=
  ⟨c.k, c.l, c.n + sign * Real.sqrt (-σ_c * cycleDet σ_c 1 c), c.m⟩

theorem realLineConjCycle_def (σ_c sign : ℝ) (c : CycleCoeffs ℝ) :
    realLineConjCycle σ_c sign c =
      ⟨c.k, c.l, c.n + sign * Real.sqrt (-σ_c * cycleDet σ_c 1 c), c.m⟩ := by rfl

/-- Lemma 4.5: `realLineConjCycle σ_c sign c` conjugates `c`
and `realLineCycle ℝ` (repaired radicand `-σ_c * cycleDet σ_c 1 c` for `σ_c ∈ {-1, 1}`), shares
real roots (Lemma 4.5(1)), and when `c.k ≠ 0`, `c` passes through
`cycleCenter σ_c c_tilde` (Lemma 4.5(2)). -/
theorem realLineConjCycle_properties {σ_c s sign : ℝ}
    (hσ : σ_c ^ 2 = 1) (hs : s ^ 2 = 1) (hsign : sign ^ 2 = 1)
    (c : CycleCoeffs ℝ) (hd : 0 ≤ -σ_c * cycleDet σ_c 1 c) :
    let c_tilde := realLineConjCycle σ_c sign c
    cycleConjCoeffs σ_c s s c_tilde c =
        (-2 * c_tilde.n * cycleDet σ_c 1 c) • realLineCycle ℝ ∧
      cycleConjCoeffs σ_c s s c_tilde (realLineCycle ℝ) =
        (2 * σ_c * c_tilde.n) • c ∧
      (∀ u : ℝ, cycleQuadric σ_c c_tilde (u, 0) = cycleQuadric σ_c c (u, 0)) ∧
      (c.k ≠ 0 → cycleQuadric σ_c c (cycleCenter σ_c c_tilde) = 0) := by
  intro c_tilde
  have hrt_sq : Real.sqrt (-σ_c * cycleDet σ_c 1 c) ^ 2 = -σ_c * cycleDet σ_c 1 c :=
    Real.sq_sqrt hd
  have hquad_n : c.l ^ 2 + σ_c * c_tilde.n ^ 2 - 2 * σ_c * c_tilde.n * c.n - c.m * c.k = 0 := by
    have hdiff : (c_tilde.n - c.n) ^ 2 = -σ_c * (c.l ^ 2 - σ_c * c.n ^ 2 - c.m * c.k) := by
      change (c.n + sign * Real.sqrt (-σ_c * cycleDet σ_c 1 c) - c.n) ^ 2 = _
      rw [add_sub_cancel_left, mul_pow, hsign, one_mul, hrt_sq, cycleDet_def]; ring
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      [linear_combination hdiff; linear_combination -hdiff]
  have hck : c_tilde.k = c.k := by rfl
  have hcl : c_tilde.l = c.l := by rfl
  have hcm : c_tilde.m = c.m := by rfl
  refine ⟨?_, ?_, fun u => by simp [cycleQuadric_def, hck, hcl, hcm], fun hk => ?_⟩
  · rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      (ext <;> simp only [cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n,
        cycleConjCoeffs_m, hck, hcl, hcm, cycleDet_def, CycleCoeffs.smul_k, CycleCoeffs.smul_l,
        CycleCoeffs.smul_n, CycleCoeffs.smul_m, realLineCycle_k, realLineCycle_l, realLineCycle_n,
        realLineCycle_m, smul_eq_mul] <;>
       first | (linear_combination -c.k * hquad_n) | (linear_combination -c.l * hquad_n)
             | (linear_combination c.n * hquad_n) | (linear_combination -c.m * hquad_n))
  · rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      (ext <;> simp only [cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n,
        cycleConjCoeffs_m, hck, hcl, hcm, CycleCoeffs.smul_k, CycleCoeffs.smul_l,
        CycleCoeffs.smul_n, CycleCoeffs.smul_m, realLineCycle_k, realLineCycle_l, realLineCycle_n,
        realLineCycle_m, smul_eq_mul] <;>
       first | ring1 | (linear_combination hquad_n))
  · rw [cycleCenter_def, cycleQuadric_def, hck, hcl]; field_simp [hk]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> linear_combination -hquad_n

/-- Counterexample witness for the radicand `+det` vs `-σ_c det` in the hyperbolic case `σ_c = 1`:
for `c = ⟨1, 0, 0, -1⟩` (`u² - v² - 1 = 0`), `cycleDet 1 1 c = +1 > 0`, and using
`n + √(cycleDet 1 1 c) = 1` gives `c_bad = ⟨1, 0, 1, -1⟩`, whose `1`-centre `(0, -1)` does not lie
on `c` (`cycleQuadric 1 c (0, -1) = -2 ≠ 0`) and for which
`cycleConjCoeffs 1 1 1 c_bad (realLineCycle ℝ)` is not proportional to `c`. -/
theorem errata_lemma4_16_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 0, -1⟩
    let c_bad : CycleCoeffs ℝ := ⟨c.k, c.l, c.n + Real.sqrt (cycleDet (1 : ℝ) 1 c), c.m⟩
    0 < cycleDet (1 : ℝ) 1 c ∧
      cycleQuadric (1 : ℝ) c (cycleCenter (1 : ℝ) c_bad) ≠ 0 ∧
      ∀ r : ℝ, cycleConjCoeffs (1 : ℝ) 1 1 c_bad (realLineCycle ℝ) ≠ r • c := by
  have hdet1 : cycleDet (1 : ℝ) 1 ⟨1, 0, 0, -1⟩ = 1 := by norm_num [cycleDet_def]
  exact ⟨by rw [hdet1]; norm_num, by norm_num [hdet1, cycleCenter_def, cycleQuadric_def],
    fun r hr => by have hk := congrArg CycleCoeffs.k hr; have hn := congrArg CycleCoeffs.n hr
                   simp [hdet1] at hk hn⟩

/-- Yaglom's parabolic inversion of the second kind `(u, v) ↦ (u, 2(k(u - l)² + m) - v)` with
respect to `v = k(u - l)² + m` (Eq. (4.10)). -/
def yaglomInversion2nd {R : Type*} [CommRing R] (k l m : R) (p : R × R) : R × R :=
  (p.1, 2 * (k * (p.1 - l) ^ 2 + m) - p.2)

theorem yaglomInversion2nd_def {R : Type*} [CommRing R] (k l m : R) (p : R × R) :
    yaglomInversion2nd k l m p = (p.1, 2 * (k * (p.1 - l) ^ 2 + m) - p.2) := by rfl

/-- Proposition 4.5 (Eq. (4.10)): repaired
decomposition of Yaglom's inversion of the second kind into reflection in the real line,
inversion in `P₂ = ⟨1, l, 0, l² + m/k⟩`, and inversion in `P₁ = ⟨1, l, 2 m, l² + m/k⟩` (`k ≠ 0`,
`m ≠ 0`, `u ≠ l`). -/
theorem yaglomInversion2nd_eq_comp_three {K : Type*} [Field K] {k l m : K}
    (hk : k ≠ 0) (hm : m ≠ 0) {p : K × K} (hul : p.1 ≠ l) :
    let P₁ : CycleCoeffs K := ⟨1, l, 2 * m, l ^ 2 + m / k⟩
    let P₂ : CycleCoeffs K := ⟨1, l, 0, l ^ 2 + m / k⟩
    let p_refl : K × K := (p.1, -p.2)
    cliffNormSq (cycleFracDenom (0 : K) 1 P₂ p_refl) ≠ 0 ∧
      cliffNormSq (cycleFracDenom (0 : K) 1 P₁ (cycleFracAct (0 : K) 1 P₂ p_refl)) ≠ 0 ∧
      cycleFracAct (0 : K) 1 P₁ (cycleFracAct (0 : K) 1 P₂ p_refl) =
        yaglomInversion2nd k l m p := by
  intro P₁ P₂ p_refl; have hsub : p.1 - l ≠ 0 := sub_ne_zero.mpr hul
  have hp2_fst : (cycleFracAct (0 : K) 1 P₂ p_refl).1 = l - (m / k) / (p.1 - l) := by
    rw [cycleFracAct_fst]; dsimp [P₂, p_refl]; field_simp [hsub]; ring
  have hp2_snd : (cycleFracAct (0 : K) 1 P₂ p_refl).2 = (m / k) * p.2 / (p.1 - l) ^ 2 := by
    rw [cycleFracAct_snd]; dsimp [P₂, p_refl]; field_simp [hsub]; ring
  refine ⟨by rw [cliffNormSq_cycleFracDenom]; dsimp [P₂, p_refl]; simpa using pow_ne_zero 2 hsub,
    by rw [cliffNormSq_cycleFracDenom, hp2_fst]; dsimp [P₁]
       rw [one_mul, show l - m / k / (p.1 - l) - l = -(m / k / (p.1 - l)) by ring]
       simpa using pow_ne_zero 2 (neg_ne_zero.mpr (div_ne_zero (div_ne_zero hm hk) hsub)),
    by ext <;> [rw [cycleFracAct_fst, hp2_fst, hp2_snd];
         rw [cycleFracAct_snd, hp2_fst, hp2_snd]] <;>
         (dsimp [P₁]; rw [yaglomInversion2nd_def]; field_simp [hsub, hk, hm]; ring)⟩

/-- Counterexample witness for the constant term `-m/k` vs `l² + m/k` in the decomposition of
Yaglom's parabolic inversion of the second kind: at `k = 1, l = 0, m = 1` and `p = (2, 0)`,
`yaglomInversion2nd 1 0 1 (2, 0) = (2, 10)`, whereas with `P₁_src = ⟨1, 0, 2, -1⟩` and
`P₂_src = ⟨1, 0, 0, -1⟩`, every ordering of the three inversions gives `(2, -6)` or `(2, 6)` (and
for `k = 1, l = 1, m = -1` at `p = (2, 0)`, `-m/k = 1` causes the second inversion denominator to
vanish identically). -/
theorem errata_prop4_17_counterexample :
    let P₁_src : CycleCoeffs ℝ := ⟨1, 0, 2, -1⟩
    let P₂_src : CycleCoeffs ℝ := ⟨1, 0, 0, -1⟩
    let R_line : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
    let p : ℝ × ℝ := (2, 0)
    yaglomInversion2nd (1 : ℝ) 0 1 p = (2, 10) ∧
      cycleFracAct (0 : ℝ) 1 P₁_src (cycleFracAct (0 : ℝ) 1 P₂_src (R_line p)) ≠
        yaglomInversion2nd (1 : ℝ) 0 1 p ∧
      R_line (cycleFracAct (0 : ℝ) 1 P₁_src (cycleFracAct (0 : ℝ) 1 P₂_src p)) ≠
        yaglomInversion2nd (1 : ℝ) 0 1 p ∧
      cycleFracAct (0 : ℝ) 1 P₂_src (cycleFracAct (0 : ℝ) 1 P₁_src (R_line p)) ≠
        yaglomInversion2nd (1 : ℝ) 0 1 p ∧
      cliffNormSq (cycleFracDenom (0 : ℝ) 1 ⟨1, 1, -2, 1⟩
        (cycleFracAct (0 : ℝ) 1 ⟨1, 1, 0, 1⟩ (R_line p))) = 0 := by
  refine ⟨by norm_num [yaglomInversion2nd_def], ?_, ?_, ?_,
    by norm_num [cliffNormSq_cycleFracDenom, cycleFracAct_fst, cycleFracAct_snd]⟩ <;>
    (intro h; have h2 := congrArg Prod.snd h;
     norm_num [cycleFracAct_fst, cycleFracAct_snd, yaglomInversion2nd_def] at h2)

end InversionsAndReflections

end Papers.arxiv_math_0512416
