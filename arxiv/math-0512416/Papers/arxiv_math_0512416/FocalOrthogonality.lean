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

public import Papers.arxiv_math_0512416.OrthogonalityAndInversions

/-!
# Focal Orthogonality (§4.3)

This module formalizes §4.3 of Vladimir V. Kisil's *Erlangen Program at Large--1: Geometry of
Invariants* (`arXiv:math/0512416`) in Lean under standard Lean axioms:

1. **Focal orthogonality and `SL(2, R)`-invariance**:
   - Definition `IsFocalOrthogonal`, trace characterization `isFocalOrthogonal_iff_trace`,
     non-symmetry `isFocalOrthogonal_not_symm`, and `SL(2, R)`-invariance
     `isFocalOrthogonal_transformCycleCoeffs`.
2. **Real-line conjugation and `GL(2)` / `SL(2)` factorization of self-adjoint cycle inversions**:
   - Action of cycle conjugation on `realLineCycle R` and preservation of `IsFocalOrthogonal`
     (`cycleConjCoeffs_realLineCycle_and_focal_invariance`).
   - Unnormalized `GL(2)` Clifford realization `gl2ToClifford`, Möbius action `gl2MobiusAct`,
     cycle representative `cycleRepGL2`, and factorization of self-adjoint (`s₁ * c.n = 0`) cycle
     inversions and conjugations as real-axis reflection followed by a `GL(2)` / `SL(2, ℝ)`
     Möbius transformation (`cycleFracAct_and_conj_factorization_of_s1_n_eq_zero`), together with
     `errata_lemma4_22_1_counterexample` for the printed sign and determinant conditions.
3. **Polynomial / invariant criteria and the f-ghost cycle**:
   - Repaired polynomial and invariant criteria for focal orthogonality
     (`isFocalOrthogonal_iff_poly_and_invariants`, `errata_prop4_23_counterexample`).
   - The f-ghost cycle `fGhostCycle` and its root, focus, and inversion properties
     (`fGhostCycle_properties`, `errata_prop4_24_counterexample`).

## Main declarations

- `Papers.arxiv_math_0512416.IsFocalOrthogonal`
- `Papers.arxiv_math_0512416.isFocalOrthogonal_iff_trace`
- `Papers.arxiv_math_0512416.isFocalOrthogonal_not_symm`
- `Papers.arxiv_math_0512416.isFocalOrthogonal_transformCycleCoeffs`
- `Papers.arxiv_math_0512416.cycleConjCoeffs_realLineCycle_and_focal_invariance`
- `Papers.arxiv_math_0512416.gl2ToClifford`, `Papers.arxiv_math_0512416.gl2MobiusAct`,
  `Papers.arxiv_math_0512416.cycleRepGL2`
- `Papers.arxiv_math_0512416.cycleFracAct_and_conj_factorization_of_s1_n_eq_zero`
- `Papers.arxiv_math_0512416.isFocalOrthogonal_iff_poly_and_invariants`
- `Papers.arxiv_math_0512416.fGhostCycle`, `Papers.arxiv_math_0512416.fGhostCycle_properties`
- `Papers.arxiv_math_0512416.errata_def4_3_trace_parabolic_counterexample`,
  `Papers.arxiv_math_0512416.errata_lemma4_22_1_counterexample`,
  `Papers.arxiv_math_0512416.errata_lemma4_22_2_counterexample`,
  `Papers.arxiv_math_0512416.errata_lemma4_22_s1_sq_counterexample`,
  `Papers.arxiv_math_0512416.errata_prop4_23_counterexample`,
  `Papers.arxiv_math_0512416.errata_prop4_24_counterexample`

## Source correspondence

- `parabolic1.tex`, §4.3.

## Formalization notes

- `errata_def4_3_trace_parabolic_counterexample`: degeneracy of the literal trace formula
  Eq. (4.12) at `σ_c = 0` vs. the non-degenerate self-adjointness condition
  `n = 0` (Definition 4.3).
- `errata_lemma4_22_1_counterexample`: printed `[[l, -m], [-k, -l]]` vs `[[l, -m], [k, -l]]` and
  missing positive-determinant condition `m k - l² > 0` for `SL(2, ℝ)` normalization (Lemma 4.6(1)
  in `parabolic1.tex`).
- `errata_lemma4_22_2_counterexample`: failure of `IsFocalOrthogonal 0 1 1` invariance under
  conjugation by a non-self-adjoint parabolic cycle (`σ_c = 0`, `s₁ * c.n ≠ 0`) despite real-line
  preservation (Lemma 4.6(2) in `parabolic1.tex`).
- `errata_lemma4_22_s1_sq_counterexample`: omitted `s₁²` factor on `σ_c n²` in the third
  coordinate of `C^{s₁}_{σ_c} R^s_{σ_c} C^{s₁}_{σ_c}` at `s₁ = 0` (`parabolic1.tex:2780`).
- `errata_prop4_23_counterexample`: sign `-σ_c n²` vs `+σ_c n²` and parabolic vs `σ_c` inner
  product in focal orthogonality (Proposition 4.6 in `parabolic1.tex`).
- `errata_prop4_24_counterexample`: `(-σ_c)`-focus vs `σ_c`-focus of the f-ghost cycle
  (Proposition 4.7(2) in `parabolic1.tex`).
-/

public section

namespace Papers.arxiv_math_0512416

section FocalOrthogonality

/-- Focal orthogonality (`c ⊥_f c_tilde`) of a cycle `c` to a cycle `c_tilde`, defined by
self-adjointness (`n = 0`) of `cycleConjCoeffs σ_c s₁ s c c_tilde` (Definition 4.3,
`parabolic1.tex:2721`; Remark 4.5, `parabolic1.tex:2736`). For `σ_c ≠ 0` and `s² = 1` over a field
of characteristic `≠ 2`, this coincides with Eq. (4.12) (`isFocalOrthogonal_iff_trace`). -/
def IsFocalOrthogonal {R : Type*} [CommRing R] (σ_c s₁ s : R) (c c_tilde : CycleCoeffs R) : Prop :=
  IsSelfAdjointCycle (cycleConjCoeffs σ_c s₁ s c c_tilde)

theorem isFocalOrthogonal_def {R : Type*} [CommRing R] (σ_c s₁ s : R) (c c_tilde : CycleCoeffs R) :
    IsFocalOrthogonal σ_c s₁ s c c_tilde ↔
      IsSelfAdjointCycle (cycleConjCoeffs σ_c s₁ s c c_tilde) := by exact Iff.rfl

/-- Matrix-trace characterization `Re tr(C^{s₁}_{σ_c} C̃^s_{σ_c} C^{s₁}_{σ_c} R^s_{σ_c}) = 0`
(Eq. (4.12), `parabolic1.tex:2730`) of `IsFocalOrthogonal` when `σ_c ≠ 0` and
`s² = 1` over a field of characteristic `≠ 2`. -/
theorem isFocalOrthogonal_iff_trace {K : Type*} [Field K] [NeZero (2 : K)]
    {σ_c : K} (hσ : σ_c ≠ 0) (s₁ : K) {s : K} (hs : s ^ 2 = 1) (c c_tilde : CycleCoeffs K) :
    IsFocalOrthogonal σ_c s₁ s c c_tilde ↔
      cliffRe (Matrix.trace (fscMatrix σ_c s₁ c * fscMatrix σ_c s c_tilde * fscMatrix σ_c s₁ c *
        fscMatrix σ_c s (realLineCycle K))) = 0 := by
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hs; exact zero_ne_one hs
  rw [isFocalOrthogonal_def, isSelfAdjointCycle_iff_cycleInnerRe hσ hs_ne,
    cycleInnerRe_def, cycleInner_def, fscMatrix_conj_eq σ_c s₁ hs]

/-- Degeneracy witness for the parabolic trace condition Eq. (4.12) in Definition 4.3
(`parabolic1.tex:2721`): at `σ_c = 0, s₁ = 1, s = 1`, `c = ⟨1, 0, 1, -1⟩`,
`c_tilde = ⟨0, 0, 1, 0⟩`, the trace vanishes while `¬ IsFocalOrthogonal 0 1 1 c c_tilde`. -/
theorem errata_def4_3_trace_parabolic_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, -1⟩
    let c_tilde : CycleCoeffs ℝ := ⟨0, 0, 1, 0⟩
    cliffRe (Matrix.trace (fscMatrix (0 : ℝ) 1 c * fscMatrix (0 : ℝ) 1 c_tilde *
        fscMatrix (0 : ℝ) 1 c * fscMatrix (0 : ℝ) 1 (realLineCycle ℝ))) = 0 ∧
      ¬ IsFocalOrthogonal (0 : ℝ) 1 1 c c_tilde := by
  intro c c_tilde
  have htr :
      cliffRe (Matrix.trace (fscMatrix (0 : ℝ) 1 c * fscMatrix (0 : ℝ) 1 c_tilde *
        fscMatrix (0 : ℝ) 1 c * fscMatrix (0 : ℝ) 1 (realLineCycle ℝ))) = 0 := by
    rw [fscMatrix_conj_eq (0 : ℝ) 1 (one_pow 2), ← cycleInner_def, ← cycleInnerRe_def,
      cycleInnerRe_realLineCycle_zero_left]
  refine ⟨htr, ?_⟩
  simp [c, c_tilde, isFocalOrthogonal_def, isSelfAdjointCycle_def]

/-- Focal orthogonality is not symmetric (Remark 4.6(1), `parabolic1.tex:2760`): for
`c = ⟨1, 1, 1, 0⟩` and `c_tilde = ⟨1, 0, 1, 0⟩` at `σ_c = -1, s₁ = 1, s = 1`,
`IsFocalOrthogonal (-1) 1 1 c c_tilde` holds while `IsFocalOrthogonal (-1) 1 1 c_tilde c`
fails. -/
theorem isFocalOrthogonal_not_symm :
    let c : CycleCoeffs ℝ := ⟨1, 1, 1, 0⟩
    let c_tilde : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    IsFocalOrthogonal (-1 : ℝ) 1 1 c c_tilde ∧ ¬ IsFocalOrthogonal (-1 : ℝ) 1 1 c_tilde c := by
  simp [isFocalOrthogonal_def, isSelfAdjointCycle_def]; norm_num

/-- `SL(2, R)`-invariance of `IsFocalOrthogonal` over every commutative ring `R` (Remark 4.6(2),
`parabolic1.tex:2767`). -/
theorem isFocalOrthogonal_transformCycleCoeffs {R : Type*} [CommRing R] (σ_c s₁ s : R)
    (c c_tilde : CycleCoeffs R) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsFocalOrthogonal σ_c s₁ s (transformCycleCoeffs c g) (transformCycleCoeffs c_tilde g) ↔
      IsFocalOrthogonal σ_c s₁ s c c_tilde := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]; exact g.prop
  have hn_eq : (cycleConjCoeffs σ_c s₁ s (transformCycleCoeffs c g)
      (transformCycleCoeffs c_tilde g)).n = (cycleConjCoeffs σ_c s₁ s c c_tilde).n := by
    simp only [cycleConjCoeffs_n, transformCycleCoeffs_k, transformCycleCoeffs_l,
      transformCycleCoeffs_n, transformCycleCoeffs_m]
    linear_combination s * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 + 1) *
      ((c.l ^ 2 - c.m * c.k) * (s * c_tilde.n) +
        (-2 * c_tilde.l * c.l + c.m * c_tilde.k + c_tilde.m * c.k) * (s₁ * c.n)) * hdet
  rw [isFocalOrthogonal_def, isFocalOrthogonal_def, isSelfAdjointCycle_def, isSelfAdjointCycle_def,
    hn_eq]

/-- Conjugation of `realLineCycle R` by an arbitrary cycle `c = (k, l, n, m)` (Lemma 4.6,
`parabolic1.tex:2776`):
1. `cycleConjCoeffs σ_c s₁ s c (realLineCycle R)` equals
   `⟨2 s s₁ σ_c k n, 2 s s₁ σ_c l n, s² (l² + σ_c s₁² n² - m k), 2 s s₁ σ_c m n⟩`;
2. over a domain, when `s * cycleDet σ_c s₁ c ≠ 0` and either `s₁ * c.n = 0` or `σ_c = 0`, this
   image is a nonzero scalar multiple of `realLineCycle R`;
3. when `s² = 1`, `s * cycleDet σ_c s₁ c ≠ 0`, and `s₁ * c.n = 0`, cycle conjugation by `c`
   preserves `IsFocalOrthogonal` (for all `σ_c`, including `σ_c = 0`; the parabolic case `σ_c = 0`
   with `s₁ * c.n ≠ 0` fails invariance in general, see `errata_lemma4_22_2_counterexample`). -/
theorem cycleConjCoeffs_realLineCycle_and_focal_invariance {R : Type*} [CommRing R] [IsDomain R]
    (σ_c s₁ s : R) (c : CycleCoeffs R) :
    cycleConjCoeffs σ_c s₁ s c (realLineCycle R) =
        ⟨2 * s * s₁ * σ_c * c.k * c.n, 2 * s * s₁ * σ_c * c.l * c.n,
         s ^ 2 * (c.l ^ 2 + σ_c * s₁ ^ 2 * c.n ^ 2 - c.m * c.k),
         2 * s * s₁ * σ_c * c.m * c.n⟩ ∧
    (s * cycleDet σ_c s₁ c ≠ 0 → (s₁ * c.n = 0 ∨ σ_c = 0) →
      ∃ r : R, r ≠ 0 ∧ cycleConjCoeffs σ_c s₁ s c (realLineCycle R) = r • realLineCycle R) ∧
    (s ^ 2 = 1 → s * cycleDet σ_c s₁ c ≠ 0 → s₁ * c.n = 0 →
      ∀ c₁ c₂ : CycleCoeffs R,
        IsFocalOrthogonal σ_c s s (cycleConjCoeffs σ_c s₁ s c c₁)
          (cycleConjCoeffs σ_c s₁ s c c₂) ↔ IsFocalOrthogonal σ_c s s c₁ c₂) := by
  have himg : cycleConjCoeffs σ_c s₁ s c (realLineCycle R) =
      ⟨2 * s * s₁ * σ_c * c.k * c.n, 2 * s * s₁ * σ_c * c.l * c.n,
       s ^ 2 * (c.l ^ 2 + σ_c * s₁ ^ 2 * c.n ^ 2 - c.m * c.k),
       2 * s * s₁ * σ_c * c.m * c.n⟩ := by ext <;> simp <;> ring
  have hprop : s * cycleDet σ_c s₁ c ≠ 0 → (s₁ * c.n = 0 ∨ σ_c = 0) →
      ∃ r : R, r ≠ 0 ∧ cycleConjCoeffs σ_c s₁ s c (realLineCycle R) = r • realLineCycle R := by
    intro hne hcond
    have hs_ne : s ≠ 0 := left_ne_zero_of_mul hne
    have hdet_ne : cycleDet σ_c s₁ c ≠ 0 := right_ne_zero_of_mul hne
    have hvan : σ_c * (s₁ * c.n) = 0 := by rcases hcond with h1 | h1 <;> simp [h1]
    have hdet_eq : c.l ^ 2 + σ_c * s₁ ^ 2 * c.n ^ 2 - c.m * c.k = cycleDet σ_c s₁ c := by
      rw [cycleDet_def]; linear_combination 2 * (s₁ * c.n) * hvan
    refine ⟨s ^ 2 * cycleDet σ_c s₁ c, mul_ne_zero (pow_ne_zero 2 hs_ne) hdet_ne, ?_⟩
    rw [himg, hdet_eq]
    ext <;> simp only [CycleCoeffs.smul_k, CycleCoeffs.smul_l, CycleCoeffs.smul_n,
      CycleCoeffs.smul_m, realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m,
      smul_eq_mul, mul_zero, mul_one]
    · linear_combination 2 * s * c.k * hvan
    · linear_combination 2 * s * c.l * hvan
    · linear_combination 2 * s * c.m * hvan
  refine ⟨himg, hprop, fun hs hne hsn c₁ c₂ => ?_⟩
  have hdet_ne : cycleDet σ_c s₁ c ≠ 0 := right_ne_zero_of_mul hne
  have hconj3 : ∀ x y : CycleCoeffs R,
      cycleConjCoeffs σ_c s s (cycleConjCoeffs σ_c s₁ s c x) (cycleConjCoeffs σ_c s₁ s c y) =
        (cycleDet σ_c s₁ c ^ 2) • cycleConjCoeffs σ_c s₁ s c (cycleConjCoeffs σ_c s s x y) := by
    intro x y; rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      (ext <;> simp [cycleDet_def, smul_eq_mul] <;> ring)
  have hn_conj : ∀ z : CycleCoeffs R,
      (cycleConjCoeffs σ_c s₁ s c z).n = cycleDet σ_c s₁ c * z.n := by
    intro z
    rw [cycleConjCoeffs_n, cycleDet_def]
    linear_combination
      s * (2 * (-z.l * c.l + σ_c * s * s₁ * z.n * c.n) + c.m * z.k + z.m * c.k) * hsn +
      (1 - s ^ 2) * σ_c * z.n * (s₁ * c.n) * hsn + (c.l ^ 2 - c.m * c.k) * z.n * hs
  rw [isFocalOrthogonal_def, isFocalOrthogonal_def, isSelfAdjointCycle_def, isSelfAdjointCycle_def,
    hconj3, CycleCoeffs.smul_n, smul_eq_mul, hn_conj]
  have hpow3 : cycleDet σ_c s₁ c ^ 2 * cycleDet σ_c s₁ c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hdet_ne) hdet_ne
  rw [← mul_assoc]
  exact mul_eq_zero_iff_left hpow3

/-- Counterexample witness for Lemma 4.6(2) (`parabolic1.tex:2776`): in the parabolic case
(`σ_c = 0`), conjugation by `c = ⟨1, 0, 1, -1⟩` (`cycleDet 0 1 c = 1 ≠ 0`) preserves the real
line (`cycleConjCoeffs 0 1 1 c (realLineCycle ℝ) = realLineCycle ℝ`), yet fails to preserve
`IsFocalOrthogonal 0 1 1` when `s₁ * c.n ≠ 0`: `c₁ = ⟨0, 1, 0, 0⟩` and `c₂ = ⟨1, 0, 0, 0⟩`
satisfy `IsFocalOrthogonal 0 1 1 c₁ c₂` while
`¬ IsFocalOrthogonal 0 1 1 (cycleConjCoeffs 0 1 1 c c₁) (cycleConjCoeffs 0 1 1 c c₂)`. -/
theorem errata_lemma4_22_2_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, -1⟩
    let c₁ : CycleCoeffs ℝ := ⟨0, 1, 0, 0⟩
    let c₂ : CycleCoeffs ℝ := ⟨1, 0, 0, 0⟩
    cycleDet (0 : ℝ) 1 c ≠ 0 ∧
      cycleConjCoeffs (0 : ℝ) 1 1 c (realLineCycle ℝ) = realLineCycle ℝ ∧
      IsFocalOrthogonal (0 : ℝ) 1 1 c₁ c₂ ∧
      ¬ IsFocalOrthogonal (0 : ℝ) 1 1
        (cycleConjCoeffs (0 : ℝ) 1 1 c c₁) (cycleConjCoeffs (0 : ℝ) 1 1 c c₂) := by
  intro c c₁ c₂
  refine ⟨by norm_num [c, cycleDet_def], by ext <;> simp [c], ?_, ?_⟩
  · simp [c₁, c₂, isFocalOrthogonal_def, isSelfAdjointCycle_def]
  · simp [c, c₁, c₂, isFocalOrthogonal_def, isSelfAdjointCycle_def]

/-- Counterexample witness for the omitted `s₁²` factor in Lemma 4.6 (`parabolic1.tex:2780`):
at `σ_c = 1, s₁ = 0, s = 1, c = ⟨1, 1, 1, 0⟩`, `cycleDet 1 0 c = 1 ≠ 0` and the third coordinate
of `cycleConjCoeffs 1 0 1 c (realLineCycle ℝ)` is `1`, whereas the printed formula
`s² (l² + σ_c n² - m k)` evaluates to `2 ≠ 1`. -/
theorem errata_lemma4_22_s1_sq_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 1, 1, 0⟩
    cycleDet (1 : ℝ) 0 c ≠ 0 ∧
      (cycleConjCoeffs (1 : ℝ) 0 1 c (realLineCycle ℝ)).n = 1 ∧
      (1 : ℝ) ^ 2 * (c.l ^ 2 + (1 : ℝ) * c.n ^ 2 - c.m * c.k) ≠ 1 := by
  intro c
  refine ⟨by norm_num [c, cycleDet_def], by simp [c], by norm_num [c]⟩

/-- Unnormalized `2 × 2` Clifford realization `[[a, b e₀], [-c e₀, d]]` of an arbitrary matrix
`M = [[a, b], [c, d]]` in `M₂(Cl(σ))`, extending `sl2ToClifford`. -/
def gl2ToClifford {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) (EPHClifford R σ) :=
  !![algebraMap R (EPHClifford R σ) (M 0 0), M 0 1 • e₀ R σ;
     -(M 1 0 • e₀ R σ), algebraMap R (EPHClifford R σ) (M 1 1)]

theorem gl2ToClifford_def {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R) :
    gl2ToClifford σ M =
      !![algebraMap R (EPHClifford R σ) (M 0 0), M 0 1 • e₀ R σ;
         -(M 1 0 • e₀ R σ), algebraMap R (EPHClifford R σ) (M 1 1)] := by rfl

@[simp] theorem gl2ToClifford_sl2 {R : Type*} [CommRing R] (σ : R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    gl2ToClifford σ g.1 = sl2ToClifford σ g := by
  rw [gl2ToClifford_def, sl2ToClifford_def]

/-- Numerator `a w + b e₀` of the unnormalized `GL(2)` Clifford Möbius action. -/
def gl2MobiusNumer {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    EPHClifford R σ :=
  algebraMap R (EPHClifford R σ) (M 0 0) * planeVec R σ p + M 0 1 • e₀ R σ

/-- Denominator `-c e₀ w + d` of the unnormalized `GL(2)` Clifford Möbius action. -/
def gl2MobiusDenom {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    EPHClifford R σ :=
  -(M 1 0 • e₀ R σ) * planeVec R σ p + algebraMap R (EPHClifford R σ) (M 1 1)

theorem gl2MobiusNumer_def {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R)
    (p : R × R) :
    gl2MobiusNumer σ M p =
      algebraMap R (EPHClifford R σ) (M 0 0) * planeVec R σ p + M 0 1 • e₀ R σ := by rfl

theorem gl2MobiusDenom_def {R : Type*} [CommRing R] (σ : R) (M : Matrix (Fin 2) (Fin 2) R)
    (p : R × R) :
    gl2MobiusDenom σ M p =
      -(M 1 0 • e₀ R σ) * planeVec R σ p + algebraMap R (EPHClifford R σ) (M 1 1) := by rfl

@[simp] theorem cliffNormSq_gl2MobiusDenom {R : Type*} [CommRing R] (σ : R)
    (M : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    cliffNormSq (gl2MobiusDenom σ M p) =
      (M 1 0 * p.1 + M 1 1) ^ 2 - σ * (M 1 0 * p.2) ^ 2 := by
  simp [gl2MobiusDenom_def, cliffNormSq_def]

/-- Coordinate fractional-linear Möbius action of an arbitrary `2 × 2` matrix `M` over a field `K`
via `cliffDiv`, extending `moebiusAct` from `SL(2, K)`. -/
def gl2MobiusAct {K : Type*} [Field K] (σ : K) (M : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  let q := cliffDiv (gl2MobiusNumer σ M p) (gl2MobiusDenom σ M p)
  (cliffE0 q, cliffE1 q)

theorem gl2MobiusAct_def {K : Type*} [Field K] (σ : K) (M : Matrix (Fin 2) (Fin 2) K)
    (p : K × K) :
    gl2MobiusAct σ M p =
      (cliffE0 (cliffDiv (gl2MobiusNumer σ M p) (gl2MobiusDenom σ M p)),
       cliffE1 (cliffDiv (gl2MobiusNumer σ M p) (gl2MobiusDenom σ M p))) := by rfl

theorem gl2MobiusAct_fst {K : Type*} [Field K] (σ : K) (M : Matrix (Fin 2) (Fin 2) K) (p : K × K) :
    (gl2MobiusAct σ M p).1 =
      (((M 0 0 * p.1 + M 0 1) * (M 1 0 * p.1 + M 1 1) - σ * (M 0 0 * p.2) * (M 1 0 * p.2)) /
        ((M 1 0 * p.1 + M 1 1) ^ 2 - σ * (M 1 0 * p.2) ^ 2)) := by
  simp [gl2MobiusAct_def, cliffDiv_def, cliffInv_def, gl2MobiusNumer_def, gl2MobiusDenom_def,
    cliffNormSq_def, div_eq_inv_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring

theorem gl2MobiusAct_snd {K : Type*} [Field K] (σ : K) (M : Matrix (Fin 2) (Fin 2) K) (p : K × K) :
    (gl2MobiusAct σ M p).2 =
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0) * p.2 /
        ((M 1 0 * p.1 + M 1 1) ^ 2 - σ * (M 1 0 * p.2) ^ 2)) := by
  simp [gl2MobiusAct_def, cliffDiv_def, cliffInv_def, gl2MobiusNumer_def, gl2MobiusDenom_def,
    cliffNormSq_def, div_eq_inv_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring

@[simp] theorem gl2MobiusAct_sl2 {K : Type*} [Field K] (σ : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (p : K × K) :
    gl2MobiusAct σ g.1 p = moebiusAct σ g p := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two g.1]; exact g.prop
  ext
  · rw [gl2MobiusAct_fst, moebiusAct_fst]; ring
  · rw [gl2MobiusAct_snd, moebiusAct_snd, hdet, one_mul]

/-- The `2 × 2` matrix representative `[[l, -m], [k, -l]]` of a self-adjoint cycle
`c = (k, l, n, m)` with determinant `m k - l²`. -/
def cycleRepGL2 {R : Type*} [CommRing R] (c : CycleCoeffs R) : Matrix (Fin 2) (Fin 2) R :=
  !![c.l, -c.m; c.k, -c.l]

theorem cycleRepGL2_def {R : Type*} [CommRing R] (c : CycleCoeffs R) :
    cycleRepGL2 c = !![c.l, -c.m; c.k, -c.l] := by rfl

@[simp] theorem det_cycleRepGL2 {R : Type*} [CommRing R] (c : CycleCoeffs R) :
    (cycleRepGL2 c).det = c.m * c.k - c.l ^ 2 := by
  rw [cycleRepGL2_def, Matrix.det_fin_two_of]; ring

/-- Factorization of cycle inversion and matrix conjugation for a self-adjoint cycle
(`s₁ * c.n = 0`):
1. Over any field `K`, `cycleFracAct σ s₁ c p` equals the real-axis reflection `(p.1, -p.2)`
   followed by the `GL(2)` Möbius action `gl2MobiusAct σ (cycleRepGL2 c)`, with identical
   denominator norms;
2. over `ℝ`, when additionally `0 < c.m * c.k - c.l ^ 2`, scaling `cycleRepGL2 c` by
   `r = (√(c.m * c.k - c.l ^ 2))⁻¹` yields `g ∈ SL(2, ℝ)` such that `cycleFracAct σ s₁ c p`
   equals `moebiusAct σ g (p.1, -p.2)` and (for `s² = 1`) `cycleConjCoeffs σ_c s₁ s c z` equals
   `(-cycleDet σ_c s₁ c) • transformCycleCoeffs ⟨z.k, z.l, -z.n, z.m⟩ g`;
3. over any commutative ring `R`,
   `fscMatrix σ_c s₁ c * fscMatrix σ_c s z * fscMatrix σ_c s₁ c` factors through
   `gl2ToClifford σ_c (cycleRepGL2 c)` and `gl2ToClifford σ_c !![-c.l, c.m; -c.k, c.l]`. -/
theorem cycleFracAct_and_conj_factorization_of_s1_n_eq_zero.{u} :
    (∀ {K : Type u} [Field K] (σ s₁ : K) (c : CycleCoeffs K), s₁ * c.n = 0 →
      ∀ p : K × K,
        cycleFracAct σ s₁ c p = gl2MobiusAct σ (cycleRepGL2 c) (p.1, -p.2) ∧
          cliffNormSq (cycleFracDenom σ s₁ c p) =
            cliffNormSq (gl2MobiusDenom σ (cycleRepGL2 c) (p.1, -p.2))) ∧
    (∀ (σ σ_c s₁ s : ℝ) (c : CycleCoeffs ℝ),
      s₁ * c.n = 0 → 0 < c.m * c.k - c.l ^ 2 →
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        g.1 = (Real.sqrt (c.m * c.k - c.l ^ 2))⁻¹ • cycleRepGL2 c ∧
        (∀ p : ℝ × ℝ, cycleFracAct σ s₁ c p = moebiusAct σ g (p.1, -p.2)) ∧
        (s ^ 2 = 1 → ∀ z : CycleCoeffs ℝ,
          cycleConjCoeffs σ_c s₁ s c z =
            (-cycleDet σ_c s₁ c) • transformCycleCoeffs ⟨z.k, z.l, -z.n, z.m⟩ g)) ∧
    (∀ {R : Type u} [CommRing R] (σ_c s₁ s : R) (c z : CycleCoeffs R), s₁ * c.n = 0 →
      fscMatrix σ_c s₁ c * fscMatrix σ_c s z * fscMatrix σ_c s₁ c =
        gl2ToClifford σ_c (cycleRepGL2 c) * fscMatrix σ_c s ⟨z.k, z.l, -z.n, z.m⟩ *
          gl2ToClifford σ_c !![-c.l, c.m; -c.k, c.l]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ σ s₁ c hsn p
    have hσsn : σ * s₁ * c.n = 0 := by rw [mul_assoc, hsn, mul_zero]
    have hD : (c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - s₁ * c.n) ^ 2 =
        (c.k * p.1 + -c.l) ^ 2 - σ * (c.k * -p.2) ^ 2 := by rw [hsn]; ring
    refine ⟨?_, ?_⟩
    · ext
      · rw [cycleFracAct_fst, gl2MobiusAct_fst, cycleRepGL2_def]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hsn, hσsn]; congr 1 <;> ring
      · rw [cycleFracAct_snd, gl2MobiusAct_snd, cycleRepGL2_def]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hsn, hσsn]; congr 1 <;> ring
    · rw [cliffNormSq_cycleFracDenom, cliffNormSq_gl2MobiusDenom, cycleRepGL2_def]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hD
  · intro σ σ_c s₁ s c hsn hpos
    set D := c.m * c.k - c.l ^ 2
    set r := (Real.sqrt D)⁻¹
    have hrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := inv_ne_zero hrt_pos.ne'
    have hr2 : r ^ 2 = D⁻¹ := by simp only [r, inv_pow, Real.sq_sqrt hpos.le]
    have hdet_g : (r • cycleRepGL2 c).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, det_cycleRepGL2, hr2]
      exact inv_mul_cancel₀ hpos.ne'
    let g : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨r • cycleRepGL2 c, hdet_g⟩
    refine ⟨g, rfl, fun p => ?_, fun hs z => ?_⟩
    · have hσsn : σ * s₁ * c.n = 0 := by rw [mul_assoc, hsn, mul_zero]
      ext
      · rw [cycleFracAct_fst, ← gl2MobiusAct_sl2, gl2MobiusAct_fst]
        simp only [g, cycleRepGL2_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, hsn, hσsn]
        have hnum : (r * c.l * p.1 + r * -c.m) * (r * c.k * p.1 + r * -c.l) -
              σ * (r * c.l * -p.2) * (r * c.k * -p.2) =
            r ^ 2 * (-(-c.l * p.1 + 0 * p.2 + c.m) * (c.k * p.1 - c.l) -
              σ * (c.l * p.2 - 0 * p.1) * (c.k * p.2 - 0)) := by ring
        have hden : (r * c.k * p.1 + r * -c.l) ^ 2 - σ * (r * c.k * -p.2) ^ 2 =
            r ^ 2 * ((c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - 0) ^ 2) := by ring
        rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hr_ne)]
      · rw [cycleFracAct_snd, ← gl2MobiusAct_sl2, gl2MobiusAct_snd]
        simp only [g, cycleRepGL2_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, hsn, hσsn]
        have hnum : (r * c.l * (r * -c.l) - r * -c.m * (r * c.k)) * -p.2 =
            r ^ 2 * (-(-c.l * p.1 + 0 * p.2 + c.m) * (c.k * p.2 - 0) -
              (c.l * p.2 - 0 * p.1) * (c.k * p.1 - c.l)) := by ring
        have hden : (r * c.k * p.1 + r * -c.l) ^ 2 - σ * (r * c.k * -p.2) ^ 2 =
            r ^ 2 * ((c.k * p.1 - c.l) ^ 2 - σ * (c.k * p.2 - 0) ^ 2) := by ring
        rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hr_ne)]
    · have hcdet : -cycleDet σ_c s₁ c = D := by
        rw [cycleDet_def]; dsimp only [D]; linear_combination σ_c * (s₁ * c.n) * hsn
      have hDr2 : D * r ^ 2 = 1 := by rw [hr2]; exact mul_inv_cancel₀ hpos.ne'
      rw [hcdet]
      ext
      · rw [cycleConjCoeffs_k, CycleCoeffs.smul_k, transformCycleCoeffs_k, smul_eq_mul]
        simp only [g, cycleRepGL2_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        linear_combination (2 * σ_c * s * z.n * c.k - σ_c * s₁ * c.n * z.k) * hsn -
          (c.l ^ 2 * z.k - 2 * c.k * c.l * z.l + c.k ^ 2 * z.m) * hDr2
      · rw [cycleConjCoeffs_l, CycleCoeffs.smul_l, transformCycleCoeffs_l, smul_eq_mul]
        simp only [g, cycleRepGL2_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        linear_combination (2 * σ_c * s * z.n * c.l - σ_c * s₁ * c.n * z.l) * hsn -
          (c.l * c.m * z.k - (c.l ^ 2 + c.m * c.k) * z.l + c.k * c.l * z.m) * hDr2
      · rw [cycleConjCoeffs_n, CycleCoeffs.smul_n, transformCycleCoeffs_n, smul_eq_mul]
        linear_combination (2 * (-z.l * c.l + σ_c * s * s₁ * z.n * c.n) * s +
            (c.m * z.k + z.m * c.k) * s - σ_c * s ^ 2 * z.n * (s₁ * c.n)) * hsn +
          (c.l ^ 2 - c.m * c.k) * z.n * hs
      · rw [cycleConjCoeffs_m, CycleCoeffs.smul_m, transformCycleCoeffs_m, smul_eq_mul]
        simp only [g, cycleRepGL2_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        linear_combination (2 * σ_c * s * z.n * c.m - σ_c * s₁ * c.n * z.m) * hsn -
          (c.m ^ 2 * z.k - 2 * c.l * c.m * z.l + c.l ^ 2 * z.m) * hDr2
  · intro R _ σ_c s₁ s c z hsn
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> apply ephClifford_ext <;>
      simp [fscMatrix_def, gl2ToClifford_def, cycleRepGL2_def, Matrix.mul_apply, Fin.sum_univ_two,
        hsn] <;> ring

/-- Counterexample witness for the printed matrix sign and `SL(2, ℝ)` normalization condition:
1. At `c = ⟨1, 1, 0, -1⟩` (`cycleDet (-1) 1 c = 2 ≠ 0`), the printed matrix `[[l, -m], [-k, -l]]`
   has determinant `0`, and at `c = ⟨1, 1, 0, 0⟩, p = (2, 0)` it has determinant `-1 ≠ 1` and
   gives `(-2/3, 0) ≠ (2, 0) = cycleFracAct (-1) 1 c (2, 0)`;
2. for the repaired matrix `cycleRepGL2 c` at `c = ⟨1, 0, 0, -1⟩` (unit circle),
   `(cycleRepGL2 c).det = -1 < 0`, so no real scalar multiple `r • cycleRepGL2 c` lies in
   `SL(2, ℝ)`, while `gl2MobiusAct (-1) (cycleRepGL2 c) (p.1, -p.2) = cycleFracAct (-1) 1 c p`. -/
theorem errata_lemma4_22_1_counterexample :
    (let c₁ : CycleCoeffs ℝ := ⟨1, 1, 0, -1⟩
     let c₂ : CycleCoeffs ℝ := ⟨1, 1, 0, 0⟩
     let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![c₁.l, -c₁.m; -c₁.k, -c₁.l]
     let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![c₂.l, -c₂.m; -c₂.k, -c₂.l]
     cycleDet (-1 : ℝ) 1 c₁ ≠ 0 ∧ M₁.det = 0 ∧
       M₂.det ≠ 1 ∧
       gl2MobiusAct (-1 : ℝ) M₂ (2, -0) = (-2 / 3, 0) ∧
       cycleFracAct (-1 : ℝ) 1 c₂ (2, 0) = (2, 0) ∧
       gl2MobiusAct (-1 : ℝ) M₂ (2, -0) ≠ cycleFracAct (-1 : ℝ) 1 c₂ (2, 0)) ∧
    (let c₃ : CycleCoeffs ℝ := ⟨1, 0, 0, -1⟩
     (cycleRepGL2 c₃).det = -1 ∧
       (∀ r : ℝ, (r • cycleRepGL2 c₃).det ≠ 1) ∧
       (∀ p : ℝ × ℝ, gl2MobiusAct (-1 : ℝ) (cycleRepGL2 c₃) (p.1, -p.2) =
         cycleFracAct (-1 : ℝ) 1 c₃ p)) := by
  refine ⟨⟨by norm_num [cycleDet_def], by norm_num [Matrix.det_fin_two_of],
    by norm_num [Matrix.det_fin_two_of],
    by ext <;> norm_num [gl2MobiusAct_fst, gl2MobiusAct_snd],
    by ext <;> norm_num [cycleFracAct_fst, cycleFracAct_snd],
    fun h => by have h1 := congrArg Prod.fst h
                norm_num [gl2MobiusAct_fst, cycleFracAct_fst] at h1⟩,
    ⟨by norm_num [det_cycleRepGL2], fun r hr => by
      rw [Matrix.det_smul, Fintype.card_fin, det_cycleRepGL2] at hr
      nlinarith [sq_nonneg r],
     fun p => (cycleFracAct_and_conj_factorization_of_s1_n_eq_zero.1 (-1 : ℝ) 1
       ⟨1, 0, 0, -1⟩ (by norm_num) p).1.symm⟩⟩

/-- Repaired polynomial and invariant characterizations of `IsFocalOrthogonal σ_c s s c c_tilde`
when `s² = 1` over any commutative ring `R` (Proposition 4.6, `parabolic1.tex:2796`):
1. `c_tilde.n * (c.l ^ 2 + σ_c * c.n ^ 2 - c.m * c.k) + c_tilde.m * c.n * c.k -
     2 * c_tilde.l * c.n * c.l + c_tilde.k * c.m * c.n = 0` (with `+ σ_c * c.n ^ 2`);
2. `c_tilde.n * cycleDet σ_c 1 c + c.n * cycleInnerRe σ_c 1 c c_tilde = 0` (with `cycleInnerRe σ_c`
   in place of the parabolic inner product). -/
theorem isFocalOrthogonal_iff_poly_and_invariants {R : Type*} [CommRing R]
    (σ_c : R) {s : R} (hs : s ^ 2 = 1) (c c_tilde : CycleCoeffs R) :
    (IsFocalOrthogonal σ_c s s c c_tilde ↔
      c_tilde.n * (c.l ^ 2 + σ_c * c.n ^ 2 - c.m * c.k) + c_tilde.m * c.n * c.k -
        2 * c_tilde.l * c.n * c.l + c_tilde.k * c.m * c.n = 0) ∧
    (IsFocalOrthogonal σ_c s s c c_tilde ↔
      c_tilde.n * cycleDet σ_c 1 c + c.n * cycleInnerRe σ_c 1 c c_tilde = 0) := by
  have hbase : IsFocalOrthogonal σ_c s s c c_tilde ↔ (cycleConjCoeffs σ_c s s c c_tilde).n = 0 := by
    rw [isFocalOrthogonal_def, isSelfAdjointCycle_def]
  have hn_eq : (cycleConjCoeffs σ_c s s c c_tilde).n =
      c_tilde.n * (c.l ^ 2 + σ_c * c.n ^ 2 - c.m * c.k) + c_tilde.m * c.n * c.k -
        2 * c_tilde.l * c.n * c.l + c_tilde.k * c.m * c.n := by
    rw [cycleConjCoeffs_n]
    linear_combination
      (2 * (-c_tilde.l * c.l) * c.n + (c.l ^ 2 - c.m * c.k) * c_tilde.n +
        (c.m * c_tilde.k + c_tilde.m * c.k) * c.n) * hs +
      σ_c * c.n ^ 2 * c_tilde.n * (s ^ 2 + 1) * hs
  have hinv_eq :
      c_tilde.n * (c.l ^ 2 + σ_c * c.n ^ 2 - c.m * c.k) + c_tilde.m * c.n * c.k -
        2 * c_tilde.l * c.n * c.l + c_tilde.k * c.m * c.n =
      c_tilde.n * cycleDet σ_c 1 c + c.n * cycleInnerRe σ_c 1 c c_tilde := by
    simp only [cycleDet_def, cycleInnerRe_eq]; ring
  exact ⟨hbase.trans (by rw [hn_eq]), hbase.trans (by rw [hn_eq, hinv_eq])⟩

/-- Counterexample witness for the sign `-σ_c n²` vs `+σ_c n²` and parabolic vs `σ_c` inner product
in focal orthogonality (Proposition 4.6, `parabolic1.tex:2796`): at `σ_c = 1, s = 1`,
`c = ⟨1, 0, 1, 0⟩`, and `c_tilde = ⟨0, 0, 1, -1⟩`, `IsFocalOrthogonal 1 1 1 c c_tilde` holds,
whereas both un-repaired expressions evaluate to `-2 ≠ 0`. -/
theorem errata_prop4_23_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    let c_tilde : CycleCoeffs ℝ := ⟨0, 0, 1, -1⟩
    IsFocalOrthogonal (1 : ℝ) 1 1 c c_tilde ∧
      c_tilde.n * (c.l ^ 2 - (1 : ℝ) * c.n ^ 2 - c.m * c.k) + c_tilde.m * c.n * c.k -
        2 * c_tilde.l * c.n * c.l + c_tilde.k * c.m * c.n ≠ 0 ∧
      c_tilde.n * cycleDet (1 : ℝ) 1 c + c.n * cycleInnerRe (0 : ℝ) 1 c c_tilde ≠ 0 := by
  refine ⟨?_, by norm_num, by norm_num [cycleDet_def, cycleInnerRe_eq]⟩
  simp [isFocalOrthogonal_def, isSelfAdjointCycle_def]
  norm_num

/-- The f-ghost cycle `C^{χ(σ)}_{σ_c} R^{σ_c}_{σ_c} C^{χ(σ)}_{σ_c}` associated to a cycle `c` for
point signature `σ` and cycle signature `σ_c` (Proposition 4.7,
`parabolic1.tex:2814`). -/
noncomputable def fGhostCycle (σ σ_c : ℝ) (c : CycleCoeffs ℝ) : CycleCoeffs ℝ :=
  cycleConjCoeffs σ_c (chiSign σ) σ_c c (realLineCycle ℝ)

theorem fGhostCycle_def (σ σ_c : ℝ) (c : CycleCoeffs ℝ) :
    fGhostCycle σ σ_c c = cycleConjCoeffs σ_c (chiSign σ) σ_c c (realLineCycle ℝ) := by rfl

/-- Properties of `fGhostCycle σ σ_c c` (`σ_c ∈ {-1, 1}`; Proposition 4.7, `parabolic1.tex:2814`):
1. When `c.n ≠ 0`, `fGhostCycle σ σ_c c` and `c` have the exact same real-axis roots;
2. when `c.k ≠ 0` and `c.n ≠ 0`, `cycleCenter (chiSign σ) (fGhostCycle σ σ_c c)` equals the
   repaired `(-σ_c)`-focus `cycleFocus (-σ_c) c`, and every line `L` (`L.k = 0`) with
   `IsFocalOrthogonal σ_c 1 1 c L` passes through `cycleFocus (-σ_c) c`
   (Proposition 4.7(2));
3. `IsFocalOrthogonal σ_c 1 1 c c_tilde` is equivalent to ordinary orthogonality
   `IsCycleOrthogonal σ_c 1 c_tilde (cycleConjCoeffs σ_c 1 1 c (realLineCycle ℝ))`, and the
   `(-chiSign σ)`-inversion in `fGhostCycle σ σ_c c` equals the `(-σ_c)`-inversion in
   `cycleConjCoeffs σ_c 1 1 c (realLineCycle ℝ)` preserving every f-orthogonal cycle `c_tilde`. -/
theorem fGhostCycle_properties (σ : ℝ) {σ_c : ℝ} (hσ : σ_c ^ 2 = 1) (c : CycleCoeffs ℝ) :
    (c.n ≠ 0 → ∀ u : ℝ, cycleQuadric σ (fGhostCycle σ σ_c c) (u, 0) = 0 ↔
      cycleQuadric σ c (u, 0) = 0) ∧
    (c.k ≠ 0 → c.n ≠ 0 →
      cycleCenter (chiSign σ) (fGhostCycle σ σ_c c) = cycleFocus (-σ_c) c ∧
      ∀ L : CycleCoeffs ℝ, L.k = 0 →
        (IsFocalOrthogonal σ_c 1 1 c L ↔ cycleQuadric σ L (cycleFocus (-σ_c) c) = 0)) ∧
    (∀ c_tilde : CycleCoeffs ℝ,
      IsFocalOrthogonal σ_c 1 1 c c_tilde ↔
        IsCycleOrthogonal σ_c 1 c_tilde (cycleConjCoeffs σ_c 1 1 c (realLineCycle ℝ))) ∧
    (∀ p : ℝ × ℝ,
      cycleFracAct σ (-chiSign σ) (fGhostCycle σ σ_c c) p =
        cycleFracAct σ (-σ_c) (cycleConjCoeffs σ_c 1 1 c (realLineCycle ℝ)) p) := by
  have hchi2 : chiSign σ ^ 2 = 1 := chiSign_sq σ
  have hσ_ne : σ_c ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
  have hchi_ne : chiSign σ ≠ 0 := fun h0 => by rw [h0] at hchi2; norm_num at hchi2
  refine ⟨fun hn u => ?_, fun hk hn => ⟨?_, fun L hLk => ?_⟩, fun c_tilde => ?_, fun p => ?_⟩
  · have hq : cycleQuadric σ (fGhostCycle σ σ_c c) (u, 0) =
        (2 * σ_c ^ 2 * chiSign σ * c.n) * cycleQuadric σ c (u, 0) := by
      simp only [fGhostCycle_def, cycleQuadric_def, cycleConjCoeffs_k, cycleConjCoeffs_l,
        cycleConjCoeffs_m, realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m]
      ring
    rw [hq, hσ, mul_one, mul_eq_zero]; simp [hchi_ne, hn]
  · ext
    · simp only [cycleCenter_fst, cycleFocus_fst, fGhostCycle_def, cycleConjCoeffs_k,
        cycleConjCoeffs_l, realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m]
      field_simp [hk, hn, hσ_ne, hchi_ne]; ring
    · rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
        rcases sq_eq_one_iff.mp hchi2 with h1 | h1 <;>
        (simp only [cycleCenter_snd, cycleFocus_snd, fGhostCycle_def, h1, cycleConjCoeffs_k,
           cycleConjCoeffs_n, realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m]
         field_simp [hk, hn]; ring)
  · rw [(isFocalOrthogonal_iff_poly_and_invariants σ_c (one_pow 2) c L).1]
    have hq_eq : cycleQuadric σ L (cycleFocus (-σ_c) c) =
        (c.n * c.k)⁻¹ * (L.n * (c.l ^ 2 + σ_c * c.n ^ 2 - c.m * c.k) + L.m * c.n * c.k -
          2 * L.l * c.n * c.l + L.k * c.m * c.n) := by
      rw [cycleQuadric_def, cycleFocus_def, hLk]; field_simp [hk, hn]; ring
    rw [hq_eq, mul_eq_zero]; simp [hk, hn]
  · rw [(isFocalOrthogonal_iff_poly_and_invariants σ_c (one_pow 2) c c_tilde).1,
      isCycleOrthogonal_iff_coeffs σ_c (one_pow 2)]
    simp only [cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n, cycleConjCoeffs_m,
      realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m]
    have h2σ : 2 * σ_c ≠ 0 := mul_ne_zero two_ne_zero hσ_ne
    exact ⟨fun h => by linear_combination 2 * σ_c * h,
      fun h => mul_left_cancel₀ h2σ (by linear_combination h)⟩
  · rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hchi2 with h1 | h1 <;>
      (ext <;>
       [rw [cycleFracAct_fst, cycleFracAct_fst]; rw [cycleFracAct_snd, cycleFracAct_snd]] <;>
       simp only [fGhostCycle_def, h1, cycleConjCoeffs_k, cycleConjCoeffs_l, cycleConjCoeffs_n,
         cycleConjCoeffs_m, realLineCycle_k, realLineCycle_l, realLineCycle_n, realLineCycle_m] <;>
       ring_nf)

/-- Counterexample witness for `(-σ_c)`-focus vs `σ_c`-focus in `fGhostCycle` (Proposition 4.7(2),
`parabolic1.tex:2825`): for `σ = -1, σ_c = -1` and
`c = ⟨1, 0, 1, 0⟩`, `cycleCenter (chiSign (-1)) (fGhostCycle (-1) (-1) c)` equals
`cycleFocus 1 c = (0, 1/2) ≠ (0, -1/2) = cycleFocus (-1) c`, and the f-orthogonal horizontal line
`L = ⟨0, 0, 1, 1⟩` (`-2 v + 1 = 0`) passes through `cycleFocus 1 c` while missing
`cycleFocus (-1) c`. -/
theorem errata_prop4_24_counterexample :
    let c : CycleCoeffs ℝ := ⟨1, 0, 1, 0⟩
    let L : CycleCoeffs ℝ := ⟨0, 0, 1, 1⟩
    cycleCenter (chiSign (-1)) (fGhostCycle (-1) (-1) c) = cycleFocus (1 : ℝ) c ∧
      cycleCenter (chiSign (-1)) (fGhostCycle (-1) (-1) c) ≠ cycleFocus (-1 : ℝ) c ∧
      IsFocalOrthogonal (-1 : ℝ) 1 1 c L ∧
      cycleQuadric (-1 : ℝ) L (cycleFocus (1 : ℝ) c) = 0 ∧
      cycleQuadric (-1 : ℝ) L (cycleFocus (-1 : ℝ) c) ≠ 0 := by
  refine ⟨by ext <;> norm_num [fGhostCycle_def, chiSign_neg_one, cycleCenter_def, cycleFocus_def],
    ?_, by simp [isFocalOrthogonal_def, isSelfAdjointCycle_def]; norm_num,
    by norm_num [cycleQuadric_def, cycleFocus_def], by norm_num [cycleQuadric_def, cycleFocus_def]⟩
  intro h; have h2 := congrArg Prod.snd h
  norm_num [fGhostCycle_def, chiSign_neg_one, cycleCenter_def, cycleFocus_def] at h2

end FocalOrthogonality

end Papers.arxiv_math_0512416
