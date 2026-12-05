module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K. Kinyon, Kenneth Kunen,
   J. D. Phillips, "Strongly Right Alternative Rings and Bol Loops", arXiv:math/0508005,
   https://arxiv.org/abs/math/0508005. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BolMagma.Basic
public import PaperLib.Algebra.NonAssociative.BolMagma.Circle

import PaperLib.Algebra.Octonion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Bol Magmas, Two-Sided Invertibility, and Strongly Right Alternative Rings

Complete Lean 4 formalization of *Strongly Right Alternative Rings and Bol Loops*
(`arXiv:math/0508005`) by Michael K. Kinyon, Kenneth Kunen, and J. D. Phillips.

## Main declarations

- `Papers.arxiv_math_0508005.lemma_rpa`: `R(a)^[n] = R(a^n)` in any unital right Bol magma.
- `Papers.arxiv_math_0508005.lemma_LR`: `a * b = 1 → c * a = 1 → b = c`.
- `Papers.arxiv_math_0508005.lemma_bijections`: unique two-sided inverse and bijectivity with
  explicit inverses for `R(a)` and `L(a)` when `a ∈ 𝒥(L)`.
- `Papers.arxiv_math_0508005.lemma_main`: if `𝒥(L)` is closed under multiplication, `(𝒥(L), ·)`
  is a Bol loop.
- `Papers.arxiv_math_0508005.lemma_left`: bijectivity and explicit inverse of `L(a * b)` and
  unique right inverse of `a * b`.
- `Papers.arxiv_math_0508005.lemma_torsion`: `a * b = 1` with `b^m = b^n` (`0 < m, n`, `m ≠ n`)
  implies `b * a = 1`.
- `Papers.arxiv_math_0508005.theorem_closed`,
  `Papers.arxiv_math_0508005.theorem_closed_torsion`: `(𝒥(L), ·)` is a right Bol loop for any
  finite (or more generally torsion) unital right Bol magma.
- `Papers.arxiv_math_0508005.corollary_loops_units`,
  `Papers.arxiv_math_0508005.corollary_loops_circle`: in a finite strongly right alternative
  ring, `(𝒰(R), ·)` (if unital) and `(𝒬(R), ○)` are right Bol loops.
- `Papers.arxiv_math_0508005.theorem_flex`: in any flexible unital right Bol magma, `(𝒥(L), ·)`
  is a Moufang loop.
- `Papers.arxiv_math_0508005.corollary_moufang_units`,
  `Papers.arxiv_math_0508005.corollary_moufang_circle`: in any alternative ring, `(𝒰(R), ·)` (if
  unital) and `(𝒬(R), ○)` are Moufang loops.
- `Papers.arxiv_math_0508005.ProblemUnits`, `Papers.arxiv_math_0508005.ProblemCircle`,
  `Papers.arxiv_math_0508005.ConjectureUnclosed`: faithful `Prop` statements of Problems 1–2 and
  the open conjecture on general Bol magmas.
- `Papers.arxiv_math_0508005.SRA3Ring`, `Papers.arxiv_math_0508005.UnitSRA4Ring`: concrete
  nonassociative strongly right alternative (non-alternative) rings and non-associative Bol/Moufang
  witnesses establishing joint non-vacuity and separation across all hypotheses.

## Source correspondence

- `main.tex` (`arXiv:math/0508005`), compiled results prior to
  `\end{document}`:
  - `\label{lem:main}` — `lemma_main`
  - `\label{thm:closed}` — `theorem_closed`, `theorem_closed_torsion`
  - `\label{coro:loops}` — `corollary_loops_units`, `corollary_loops_circle`
  - `\label{thm:flex}` — `theorem_flex`
  - `\label{coro:Moufang}` — `corollary_moufang_units`, `corollary_moufang_circle`
  - `\label{lem:rpa}` — `lemma_rpa`
  - `\label{lem:LR}` — `lemma_LR`
  - `\label{lem:bijections}` — `lemma_bijections`
  - `\label{lem:left}` — `lemma_left`
  - `\label{lem:torsion}` — `lemma_torsion`
  - `\label{prob:units}`, open conjecture — `ProblemUnits`,
    `ProblemCircle`, `ConjectureUnclosed`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_math_0508005

open PaperLib

/-! ### Core Lemmas and Main Theorems -/

section CoreResults

/-- In any unital right Bol magma `L`, the `n`-th iterate of right translation `(· * a)` equals
right multiplication by `a^n` for every `n : ℕ` and `a : L`. -/
theorem lemma_rpa {L : Type*} [MulOneClass L] [IsRightBolMagma L] (n : ℕ) (a : L) :
    (fun x : L ↦ x * a)^[n] = (· * MulOneClass.magmaPow a n) :=
  funext (IsRightBolMagma.right_mul_iterate a n)

/-- If `a, b, c` in a unital right Bol magma satisfy `a * b = 1` and `c * a = 1`, then `b = c`. -/
theorem lemma_LR {L : Type*} [MulOneClass L] [IsRightBolMagma L] {a b c : L}
    (hab : a * b = 1) (hca : c * a = 1) : b = c :=
  IsRightBolMagma.eq_of_mul_one_of_mul_one hab hca

/-- For every two-sided invertible element `a` of a unital right Bol magma `L`:
(1) `a` has a unique two-sided inverse `a'` lying in `twoSidedUnits L`;
(2) right translation `(· * a)` is bijective with inverse `(· * a')`;
(3) left translation `(a * ·)` is bijective with inverse `x ↦ (a' * (x * a)) * a'`. -/
theorem lemma_bijections {L : Type*} [MulOneClass L] [IsRightBolMagma L] {a : L}
    (ha : a ∈ NonAssocRing.twoSidedUnits L) :
    (∃! a' : L, NonAssocRing.IsTwoSidedInverse a a' ∧ a' ∈ NonAssocRing.twoSidedUnits L) ∧
      (∀ a' : L, NonAssocRing.IsTwoSidedInverse a a' →
        Function.Bijective (· * a) ∧
        (∀ x : L, (x * a) * a' = x) ∧ (∀ x : L, (x * a') * a = x) ∧
        Function.Bijective (a * ·) ∧
        (∀ x : L, (a' * ((a * x) * a)) * a' = x) ∧
        (∀ x : L, a * ((a' * (x * a)) * a') = x)) := by
  rw [NonAssocRing.twoSidedUnits_def, Set.mem_ofPred_eq] at ha
  obtain ⟨a₀, ha₀⟩ := ha
  refine ⟨⟨a₀, ⟨ha₀, (IsRightBolMagma.twoSidedInverse_unique ha₀).1⟩, fun a₁ ⟨ha₁, _⟩ ↦ ?_⟩,
    fun a' ha' ↦ ?_⟩
  · exact (IsRightBolMagma.twoSidedInverse_unique ha₀).2.2 a₁ ha₁.2
  · exact ⟨IsRightBolMagma.bijective_mul_right ha',
      IsRightBolMagma.mul_inv_cancel_right ha',
      IsRightBolMagma.inv_mul_cancel_right ha',
      IsRightBolMagma.bijective_mul_left ha',
      IsRightBolMagma.left_inv_mul_apply ha',
      IsRightBolMagma.mul_left_inv_right_apply ha'⟩

/-- If `L` is a unital right Bol magma whose two-sided invertible subset `twoSidedUnits L` is
closed under multiplication, then `twoSidedUnits L` forms a right Bol loop under the multiplication
of `L`. -/
theorem lemma_main {L : Type*} [MulOneClass L] [IsRightBolMagma L]
    (hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) :
    ∃ inst : Loop (NonAssocRing.twoSidedUnits L),
      (∀ x y : NonAssocRing.twoSidedUnits L,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits L) : L) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits L) : L) = 1 ∧
      @Loop.IsRightBol _ inst :=
  ⟨IsRightBolMagma.twoSidedUnitsLoop hmul,
    IsRightBolMagma.coe_twoSidedUnitsLoop_mul hmul,
    IsRightBolMagma.coe_twoSidedUnitsLoop_one hmul,
    IsRightBolMagma.isRightBol_twoSidedUnitsLoop hmul⟩

/-- For two-sided invertible elements `a, b` (with two-sided inverses `a', b'`) in a unital right
Bol magma `L`, left translation `((a * b) * ·)` is bijective with inverse
`x ↦ (((b' * a') * ((x * b) * a)) * a') * b'`, and `a * b` admits a unique right inverse in `L`,
given explicitly by `(((b' * a') * (b * a)) * a') * b'`. -/
theorem lemma_left {L : Type*} [MulOneClass L] [IsRightBolMagma L] {a a' b b' : L}
    (ha' : NonAssocRing.IsTwoSidedInverse a a') (hb' : NonAssocRing.IsTwoSidedInverse b b') :
    Function.Bijective ((a * b) * ·) ∧
      (∀ x : L, ((((b' * a') * (((a * b * x) * b) * a)) * a') * b') = x) ∧
      (∀ x : L, (a * b) * ((((b' * a') * ((x * b) * a)) * a') * b') = x) ∧
      (∃! c : L, (a * b) * c = 1) ∧
      (a * b) * ((((b' * a') * (b * a)) * a') * b') = 1 := by
  refine ⟨IsRightBolMagma.bijective_mul_left_mul ha' hb', fun y ↦ ?_, fun x ↦ ?_,
    IsRightBolMagma.existsUnique_mul_right_inv ha' hb',
    IsRightBolMagma.mul_right_inv_formula ha' hb'⟩
  · rw [IsRightBolMagma.right_bol b' a' (((((a * b) * y) * b) * a)),
      IsRightBolMagma.right_bol a b y,
      IsRightBolMagma.left_inv_mul_apply ha' ((b * y) * b)]
    exact IsRightBolMagma.left_inv_mul_apply hb' y
  · have h1 : (((b' * a') * ((x * b) * a)) * a') = b' * ((a' * ((x * b) * a)) * a') :=
      IsRightBolMagma.right_bol b' a' ((x * b) * a)
    let s : L := (a' * ((x * b) * a)) * a'
    have hs : a * s = x * b := IsRightBolMagma.mul_left_inv_right_apply ha' (x * b)
    have h2 : (b * ((b' * s) * b')) * b = s := by
      rw [← IsRightBolMagma.right_bol b b' s, hb'.2, one_mul,
        IsRightBolMagma.inv_mul_cancel_right hb' s]
    have h3 : ((a * b) * ((b' * s) * b')) * b = x * b := by
      rw [IsRightBolMagma.right_bol a b ((b' * s) * b'), h2, hs]
    have h4 := congrArg (· * b') h3
    simpa only [h1, IsRightBolMagma.mul_inv_cancel_right hb'] using h4

/-- If `a * b = 1` in a unital right Bol magma `L` and `b` satisfies `b^m = b^n` for distinct
positive integers `m, n`, then `b * a = 1`. -/
theorem lemma_torsion {L : Type*} [MulOneClass L] [IsRightBolMagma L] {a b : L}
    (hab : a * b = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n)
    (hpow : MulOneClass.magmaPow b m = MulOneClass.magmaPow b n) : b * a = 1 :=
  IsRightBolMagma.mul_one_eq_one_of_torsion hab hm hn hne hpow

/-- **Torsion generalization**: if `L` is a torsion unital right Bol magma, then
`twoSidedUnits L` is closed under multiplication and forms a right Bol loop under the
multiplication of `L`. -/
theorem theorem_closed_torsion {L : Type*} [MulOneClass L] [IsRightBolMagma L]
    (htor : MulOneClass.IsTorsion L) :
    (∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) ∧
    ∃ inst : Loop (NonAssocRing.twoSidedUnits L),
      (∀ x y : NonAssocRing.twoSidedUnits L,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits L) : L) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits L) : L) = 1 ∧
      @Loop.IsRightBol _ inst :=
  have hmul : ∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L :=
    IsRightBolMagma.twoSidedUnits_mul_mem_of_isTorsion htor
  ⟨hmul, IsRightBolMagma.twoSidedUnitsLoop hmul,
    IsRightBolMagma.coe_twoSidedUnitsLoop_mul hmul,
    IsRightBolMagma.coe_twoSidedUnitsLoop_one hmul,
    IsRightBolMagma.isRightBol_twoSidedUnitsLoop hmul⟩

/-- If `L` is a finite unital right Bol magma, then `twoSidedUnits L` is closed under
multiplication and forms a right Bol loop under the multiplication of `L`. -/
theorem theorem_closed {L : Type*} [MulOneClass L] [IsRightBolMagma L] [Finite L] :
    (∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) ∧
    ∃ inst : Loop (NonAssocRing.twoSidedUnits L),
      (∀ x y : NonAssocRing.twoSidedUnits L,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits L) : L) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits L) : L) = 1 ∧
      @Loop.IsRightBol _ inst :=
  theorem_closed_torsion MulOneClass.IsTorsion.of_finite

/-- For a finite strongly right alternative ring `R` with unity, the set `twoSidedUnits R` of
units is closed under ring multiplication and forms a right Bol loop. -/
theorem corollary_loops_units {R : Type*} [NonAssocRing R] [IsStronglyRightAlternative R]
    [Finite R] :
    (∀ ⦃a b : R⦄, a ∈ NonAssocRing.twoSidedUnits R →
      b ∈ NonAssocRing.twoSidedUnits R → a * b ∈ NonAssocRing.twoSidedUnits R) ∧
    ∃ inst : Loop (NonAssocRing.twoSidedUnits R),
      (∀ x y : NonAssocRing.twoSidedUnits R,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits R) : R) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits R) : R) = 1 ∧
      @Loop.IsRightBol _ inst :=
  theorem_closed

private def quasiregularEquivCircleUnits (R : Type*) [NonUnitalNonAssocRing R] :
    {x : R // NonAssocRing.IsQuasiregular x} ≃ NonAssocRing.twoSidedUnits (CircleMul R) where
  toFun x := ⟨⟨x.1⟩, NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr x.2⟩
  invFun y := ⟨y.1.val, NonAssocRing.mem_twoSidedUnits_circleMul_iff.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def quasiregularLoopOfCircleLoop {R : Type*} [NonUnitalNonAssocRing R]
    (inst : Loop (NonAssocRing.twoSidedUnits (CircleMul R)))
    (hone : ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits (CircleMul R)) : CircleMul R) =
      1) :
    Loop {x : R // NonAssocRing.IsQuasiregular x} :=
  let e := quasiregularEquivCircleUnits R
  { one := ⟨0, NonAssocRing.zero_isQuasiregular⟩
    mul := fun x y ↦ e.symm (@Mul.mul _ inst.toMul (e x) (e y))
    ldiv := fun x y ↦ e.symm (@Quasigroup.ldiv _ inst.toQuasigroup (e x) (e y))
    rdiv := fun x y ↦ e.symm (@Quasigroup.rdiv _ inst.toQuasigroup (e x) (e y))
    one_mul := fun x ↦ e.injective <| by
      have he1 : e ⟨0, NonAssocRing.zero_isQuasiregular⟩ = @One.one _ inst.toOne :=
        Subtype.ext hone.symm
      change e (e.symm (@Mul.mul _ inst.toMul (e ⟨0, NonAssocRing.zero_isQuasiregular⟩) (e x))) =
        e x
      rw [Equiv.apply_symm_apply, he1]
      exact @MulOneClass.one_mul _ inst.toMulOneClass (e x)
    mul_one := fun x ↦ e.injective <| by
      have he1 : e ⟨0, NonAssocRing.zero_isQuasiregular⟩ = @One.one _ inst.toOne :=
        Subtype.ext hone.symm
      change e (e.symm (@Mul.mul _ inst.toMul (e x) (e ⟨0, NonAssocRing.zero_isQuasiregular⟩))) =
        e x
      rw [Equiv.apply_symm_apply, he1]
      exact @MulOneClass.mul_one _ inst.toMulOneClass (e x)
    mul_ldiv_cancel := fun x y ↦ e.injective <| by
      change e (e.symm (@Mul.mul _ inst.toMul (e x)
        (e (e.symm (@Quasigroup.ldiv _ inst.toQuasigroup (e x) (e y)))))) = e y
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact @Quasigroup.mul_ldiv_cancel _ inst.toQuasigroup (e x) (e y)
    ldiv_mul_cancel := fun x y ↦ e.injective <| by
      change e (e.symm (@Quasigroup.ldiv _ inst.toQuasigroup (e x)
        (e (e.symm (@Mul.mul _ inst.toMul (e x) (e y)))))) = e y
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact @Quasigroup.ldiv_mul_cancel _ inst.toQuasigroup (e x) (e y)
    rdiv_mul_cancel := fun x y ↦ e.injective <| by
      change e (e.symm (@Mul.mul _ inst.toMul
        (e (e.symm (@Quasigroup.rdiv _ inst.toQuasigroup (e x) (e y)))) (e y))) = e x
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact @Quasigroup.rdiv_mul_cancel _ inst.toQuasigroup (e x) (e y)
    mul_rdiv_cancel := fun x y ↦ e.injective <| by
      change e (e.symm (@Quasigroup.rdiv _ inst.toQuasigroup
        (e (e.symm (@Mul.mul _ inst.toMul (e x) (e y)))) (e y))) = e x
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact @Quasigroup.mul_rdiv_cancel _ inst.toQuasigroup (e x) (e y) }

private theorem quasiregularLoopOfCircleLoop_mul {R : Type*} [NonUnitalNonAssocRing R]
    (inst : Loop (NonAssocRing.twoSidedUnits (CircleMul R)))
    (hmul : ∀ x y : NonAssocRing.twoSidedUnits (CircleMul R),
      ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits (CircleMul R)) : CircleMul R) =
        x.1 * y.1)
    (hone : ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits (CircleMul R)) : CircleMul R) =
      1)
    (x y : {x : R // NonAssocRing.IsQuasiregular x}) :
    ((@Mul.mul _ (quasiregularLoopOfCircleLoop inst hone).toMul x y :
      {x : R // NonAssocRing.IsQuasiregular x}) : R) = x.1 + y.1 + x.1 * y.1 :=
  congrArg CircleMul.val
    (hmul (quasiregularEquivCircleUnits R x) (quasiregularEquivCircleUnits R y))

private theorem quasiregularLoopOfCircleLoop_isRightBol {R : Type*} [NonUnitalNonAssocRing R]
    (inst : Loop (NonAssocRing.twoSidedUnits (CircleMul R)))
    (hone : ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits (CircleMul R)) : CircleMul R) =
      1)
    (hbol : @Loop.IsRightBol _ inst) :
    @Loop.IsRightBol _ (quasiregularLoopOfCircleLoop inst hone) := by
  intro x y z
  let e := quasiregularEquivCircleUnits R
  apply e.injective
  change @Mul.mul _ inst.toMul (e (e.symm (@Mul.mul _ inst.toMul
      (e (e.symm (@Mul.mul _ inst.toMul (e z) (e x)))) (e y)))) (e x) =
    @Mul.mul _ inst.toMul (e z) (e (e.symm (@Mul.mul _ inst.toMul
      (e (e.symm (@Mul.mul _ inst.toMul (e x) (e y)))) (e x))))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact hbol (e x) (e y) (e z)

private theorem quasiregularLoopOfCircleLoop_isMoufang {R : Type*} [NonUnitalNonAssocRing R]
    (inst : Loop (NonAssocRing.twoSidedUnits (CircleMul R)))
    (hone : ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits (CircleMul R)) : CircleMul R) =
      1)
    (hmouf : @Loop.IsMoufang _ inst) :
    @Loop.IsMoufang _ (quasiregularLoopOfCircleLoop inst hone) := by
  intro x y z
  let e := quasiregularEquivCircleUnits R
  apply e.injective
  change @Mul.mul _ inst.toMul (e x) (e (e.symm (@Mul.mul _ inst.toMul (e y)
      (e (e.symm (@Mul.mul _ inst.toMul (e x) (e z))))))) =
    @Mul.mul _ inst.toMul (e (e.symm (@Mul.mul _ inst.toMul
      (e (e.symm (@Mul.mul _ inst.toMul (e x) (e y)))) (e x)))) (e z)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact hmouf (e x) (e y) (e z)

/-- For a finite strongly right alternative ring `R` (without assuming unity), the set of
quasiregular elements `{x : R | NonAssocRing.IsQuasiregular x}` is closed under circle
multiplication `x ○ y = x + y + x * y` and forms a right Bol loop. -/
theorem corollary_loops_circle {R : Type*} [NonUnitalNonAssocRing R]
    [IsStronglyRightAlternative R] [Finite R] :
    (∀ ⦃a b : R⦄, NonAssocRing.IsQuasiregular a → NonAssocRing.IsQuasiregular b →
      NonAssocRing.IsQuasiregular (a + b + a * b)) ∧
    ∃ inst : Loop {x : R // NonAssocRing.IsQuasiregular x},
      (∀ x y : {x : R // NonAssocRing.IsQuasiregular x},
        ((@Mul.mul _ inst.toMul x y : {x : R // NonAssocRing.IsQuasiregular x}) : R) =
          x.1 + y.1 + x.1 * y.1) ∧
      ((@One.one _ inst.toOne : {x : R // NonAssocRing.IsQuasiregular x}) : R) = 0 ∧
      @Loop.IsRightBol _ inst := by
  have hclosed := theorem_closed (L := CircleMul R)
  refine ⟨fun a b ha hb ↦ ?_, ?_⟩
  · have hmem : (⟨a⟩ : CircleMul R) * ⟨b⟩ ∈ NonAssocRing.twoSidedUnits (CircleMul R) :=
      hclosed.1 (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr ha)
        (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr hb)
    exact NonAssocRing.mem_twoSidedUnits_circleMul_iff.mp hmem
  · obtain ⟨inst, hmul, hone, hbol⟩ := hclosed.2
    exact ⟨quasiregularLoopOfCircleLoop inst hone,
      quasiregularLoopOfCircleLoop_mul inst hmul hone, rfl,
      quasiregularLoopOfCircleLoop_isRightBol inst hone hbol⟩

/-- If `L` is a flexible unital right Bol magma, then `twoSidedUnits L` is closed under
multiplication and forms a Moufang loop under the multiplication of `L`. -/
theorem theorem_flex {L : Type*} [MulOneClass L] [IsRightBolMagma L] [IsFlexible L] :
    (∀ ⦃a b : L⦄, a ∈ NonAssocRing.twoSidedUnits L →
      b ∈ NonAssocRing.twoSidedUnits L → a * b ∈ NonAssocRing.twoSidedUnits L) ∧
    ∃ inst : Loop (NonAssocRing.twoSidedUnits L),
      (∀ x y : NonAssocRing.twoSidedUnits L,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits L) : L) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits L) : L) = 1 ∧
      @Loop.IsMoufang _ inst :=
  ⟨IsRightBolMagma.twoSidedUnits_mul_mem_of_isFlexible,
    IsRightBolMagma.twoSidedUnitsLoop IsRightBolMagma.twoSidedUnits_mul_mem_of_isFlexible,
    IsRightBolMagma.coe_twoSidedUnitsLoop_mul
      IsRightBolMagma.twoSidedUnits_mul_mem_of_isFlexible,
    IsRightBolMagma.coe_twoSidedUnitsLoop_one
      IsRightBolMagma.twoSidedUnits_mul_mem_of_isFlexible,
    IsRightBolMagma.isMoufang_twoSidedUnitsLoop⟩

/-- For an arbitrary (not necessarily finite) alternative ring `R` with unity, `twoSidedUnits R` is
closed under ring multiplication and forms a Moufang loop. -/
theorem corollary_moufang_units {R : Type*} [NonAssocRing R] [IsAlternative R] :
    (∀ ⦃a b : R⦄, a ∈ NonAssocRing.twoSidedUnits R →
      b ∈ NonAssocRing.twoSidedUnits R → a * b ∈ NonAssocRing.twoSidedUnits R) ∧
    ∃ inst : Loop (NonAssocRing.twoSidedUnits R),
      (∀ x y : NonAssocRing.twoSidedUnits R,
        ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits R) : R) = x.1 * y.1) ∧
      ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits R) : R) = 1 ∧
      @Loop.IsMoufang _ inst :=
  theorem_flex

/-- For an arbitrary (not necessarily unital or finite) alternative ring `R`, the set of
quasiregular elements `{x : R | NonAssocRing.IsQuasiregular x}` is closed under circle
multiplication `x ○ y = x + y + x * y` and forms a Moufang loop. -/
theorem corollary_moufang_circle {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] :
    (∀ ⦃a b : R⦄, NonAssocRing.IsQuasiregular a → NonAssocRing.IsQuasiregular b →
      NonAssocRing.IsQuasiregular (a + b + a * b)) ∧
    ∃ inst : Loop {x : R // NonAssocRing.IsQuasiregular x},
      (∀ x y : {x : R // NonAssocRing.IsQuasiregular x},
        ((@Mul.mul _ inst.toMul x y : {x : R // NonAssocRing.IsQuasiregular x}) : R) =
          x.1 + y.1 + x.1 * y.1) ∧
      ((@One.one _ inst.toOne : {x : R // NonAssocRing.IsQuasiregular x}) : R) = 0 ∧
      @Loop.IsMoufang _ inst := by
  have hclosed := theorem_flex (L := CircleMul R)
  refine ⟨fun a b ha hb ↦ ?_, ?_⟩
  · have hmem : (⟨a⟩ : CircleMul R) * ⟨b⟩ ∈ NonAssocRing.twoSidedUnits (CircleMul R) :=
      hclosed.1 (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr ha)
        (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr hb)
    exact NonAssocRing.mem_twoSidedUnits_circleMul_iff.mp hmem
  · obtain ⟨inst, hmul, hone, hmouf⟩ := hclosed.2
    exact ⟨quasiregularLoopOfCircleLoop inst hone,
      quasiregularLoopOfCircleLoop_mul inst hmul hone, rfl,
      quasiregularLoopOfCircleLoop_isMoufang inst hone hmouf⟩

end CoreResults

/-! ### Open Problems and Conjecture Stated as Propositions -/

section OpenProblems

universe u

/-- Goodaire's Problem 1: in every strongly right alternative ring `R` with unity, does the set
`twoSidedUnits R` of units form a right Bol loop under multiplication (equivalently, is it closed
under multiplication)? -/
def ProblemUnits : Prop :=
  ∀ (R : Type u) [NonAssocRing R] [IsStronglyRightAlternative R],
    ∀ ⦃a b : R⦄, a ∈ NonAssocRing.twoSidedUnits R →
      b ∈ NonAssocRing.twoSidedUnits R → a * b ∈ NonAssocRing.twoSidedUnits R

/-- Goodaire's Problem 2: in every strongly right alternative ring `R` (without assuming unity),
does the set of quasiregular elements form a right Bol loop under circle multiplication? -/
def ProblemCircle : Prop :=
  ∀ (R : Type u) [NonUnitalNonAssocRing R] [IsStronglyRightAlternative R],
    ∀ ⦃a b : R⦄, NonAssocRing.IsQuasiregular a → NonAssocRing.IsQuasiregular b →
      NonAssocRing.IsQuasiregular (a + b + a * b)

/-- Conjecture: there exists a unital right Bol magma `L` whose set `twoSidedUnits L` is not
closed under multiplication. -/
def ConjectureUnclosed : Prop :=
  ∃ (L : Type u) (_ : MulOneClass L) (_ : IsRightBolMagma L)
    (a b : L), a ∈ NonAssocRing.twoSidedUnits L ∧ b ∈ NonAssocRing.twoSidedUnits L ∧
      ¬ (a * b ∈ NonAssocRing.twoSidedUnits L)

/-- Equivalence between `ProblemUnits` (closure under multiplication) and existence of a right Bol
loop structure on `twoSidedUnits R` for every unital strongly right alternative ring `R`. -/
theorem problemUnits_iff_bolLoop :
    ProblemUnits.{u} ↔
      ∀ (R : Type u) [NonAssocRing R] [IsStronglyRightAlternative R],
        ∃ inst : Loop (NonAssocRing.twoSidedUnits R),
          (∀ x y : NonAssocRing.twoSidedUnits R,
            ((@Mul.mul _ inst.toMul x y : NonAssocRing.twoSidedUnits R) : R) = x.1 * y.1) ∧
          ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits R) : R) = 1 ∧
          @Loop.IsRightBol _ inst := by
  constructor
  · intro h R _ _
    obtain ⟨inst, hmul, hone, hbol⟩ := lemma_main (h R)
    exact ⟨inst, hmul, hone, hbol⟩
  · intro h R _ _ a b ha hb
    obtain ⟨inst, hmul, hone, hbol⟩ := h R
    let x : NonAssocRing.twoSidedUnits R := ⟨a, ha⟩
    let y : NonAssocRing.twoSidedUnits R := ⟨b, hb⟩
    let xy := @Mul.mul _ inst.toMul x y
    let xyInv := @Loop.rightInv _ inst xy
    have hmul_eq : xy.1 = a * b := hmul x y
    have h1 : xy.1 * xyInv.1 = 1 := by
      have hr : ((@Mul.mul _ inst.toMul xy xyInv : NonAssocRing.twoSidedUnits R) : R) =
          ((@One.one _ inst.toOne : NonAssocRing.twoSidedUnits R) : R) :=
        congrArg Subtype.val (@Loop.mul_rightInv _ inst xy)
      simpa only [hmul xy xyInv, hone] using hr
    have h2 : xyInv.1 * xy.1 = 1 := by
      have hb_mag : @IsRightBolMagma (NonAssocRing.twoSidedUnits R) inst.toMul :=
        @Loop.IsRightBol.toIsRightBolMagma _ inst hbol
      have hts : @Loop.HasTwoSidedInverses (NonAssocRing.twoSidedUnits R) inst := fun z ↦ by
        let _ := inst
        exact (IsRightBolMagma.eq_of_mul_one_of_mul_one
          (@Loop.mul_rightInv _ inst z) (@Loop.leftInv_mul _ inst z)).symm
      have hl : @Mul.mul _ inst.toMul xyInv xy = @One.one _ inst.toOne := by
        dsimp only [xyInv]
        rw [← hts xy]
        exact @Loop.leftInv_mul _ inst xy
      have hl_val := congrArg Subtype.val hl
      rwa [hmul xyInv xy, hone] at hl_val
    exact NonAssocRing.mem_twoSidedUnits_iff.mpr ⟨xyInv.1, hmul_eq ▸ h2, hmul_eq ▸ h1⟩

/-- Equivalence between `ProblemCircle` (closure of quasiregular elements under circle
multiplication) and existence of a right Bol loop structure on quasiregular elements under `○`. -/
theorem problemCircle_iff_bolLoop :
    ProblemCircle.{u} ↔
      ∀ (R : Type u) [NonUnitalNonAssocRing R] [IsStronglyRightAlternative R],
        ∃ inst : Loop {x : R // NonAssocRing.IsQuasiregular x},
          (∀ x y : {x : R // NonAssocRing.IsQuasiregular x},
            ((@Mul.mul _ inst.toMul x y : {x : R // NonAssocRing.IsQuasiregular x}) : R) =
              x.1 + y.1 + x.1 * y.1) ∧
          ((@One.one _ inst.toOne : {x : R // NonAssocRing.IsQuasiregular x}) : R) = 0 ∧
          @Loop.IsRightBol _ inst := by
  constructor
  · intro h R _ _
    have hclosed : ∀ ⦃a b : CircleMul R⦄, a ∈ NonAssocRing.twoSidedUnits (CircleMul R) →
        b ∈ NonAssocRing.twoSidedUnits (CircleMul R) →
        a * b ∈ NonAssocRing.twoSidedUnits (CircleMul R) := fun a b ha hb ↦
      NonAssocRing.mem_twoSidedUnits_circleMul_iff.mpr
        (h R (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mp ha)
          (NonAssocRing.mem_twoSidedUnits_circleMul_iff.mp hb))
    obtain ⟨inst, hmul, hone, hbol⟩ := lemma_main hclosed
    exact ⟨quasiregularLoopOfCircleLoop inst hone,
      quasiregularLoopOfCircleLoop_mul inst hmul hone, rfl,
      quasiregularLoopOfCircleLoop_isRightBol inst hone hbol⟩
  · intro h R _ _ a b ha hb
    obtain ⟨inst, hmul, hone, hbol⟩ := h R
    let x : {x : R // NonAssocRing.IsQuasiregular x} := ⟨a, ha⟩
    let y : {x : R // NonAssocRing.IsQuasiregular x} := ⟨b, hb⟩
    let xy := @Mul.mul _ inst.toMul x y
    let xyInv := @Loop.rightInv _ inst xy
    have hmul_eq : xy.1 = a + b + a * b := hmul x y
    have h1 : xy.1 + xyInv.1 + xy.1 * xyInv.1 = 0 := by
      have hr : ((@Mul.mul _ inst.toMul xy xyInv :
          {x : R // NonAssocRing.IsQuasiregular x}) : R) =
          ((@One.one _ inst.toOne : {x : R // NonAssocRing.IsQuasiregular x}) : R) :=
        congrArg Subtype.val (@Loop.mul_rightInv _ inst xy)
      simpa only [hmul xy xyInv, hone] using hr
    have h2 : xyInv.1 + xy.1 + xyInv.1 * xy.1 = 0 := by
      have hb_mag : @IsRightBolMagma {x : R // NonAssocRing.IsQuasiregular x} inst.toMul :=
        @Loop.IsRightBol.toIsRightBolMagma _ inst hbol
      have hts : @Loop.HasTwoSidedInverses {x : R // NonAssocRing.IsQuasiregular x} inst :=
        fun z ↦ by
          let _ := inst
          exact (IsRightBolMagma.eq_of_mul_one_of_mul_one
            (@Loop.mul_rightInv _ inst z) (@Loop.leftInv_mul _ inst z)).symm
      have hl : @Mul.mul _ inst.toMul xyInv xy = @One.one _ inst.toOne := by
        dsimp only [xyInv]
        rw [← hts xy]
        exact @Loop.leftInv_mul _ inst xy
      have hl_val : ((@Mul.mul _ inst.toMul xyInv xy :
          {x : R // NonAssocRing.IsQuasiregular x}) : R) =
          ((@One.one _ inst.toOne : {x : R // NonAssocRing.IsQuasiregular x}) : R) :=
        congrArg Subtype.val hl
      rwa [hmul xyInv xy, hone] at hl_val
    exact NonAssocRing.isQuasiregular_iff.mpr ⟨xyInv.1, hmul_eq ▸ h1, hmul_eq ▸ h2⟩

end OpenProblems

/-! ### Intended-Domain Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- A 3-dimensional non-unital strongly right alternative ring over a commutative ring `R`, with
multiplication `(a, b, c) * (d, e, f) = (a * e, b * e, b * d)`, separating strong right
alternativity from alternativity. -/
@[ext]
structure SRA3Ring (R : Type*) where
  /-- First coordinate. -/
  fst : R
  /-- Second coordinate. -/
  snd : R
  /-- Third coordinate. -/
  thd : R
  deriving DecidableEq

namespace SRA3Ring

section Ring

variable {R : Type*} [CommRing R]

/-- Coordinatewise additive commutative group structure on `SRA3Ring R`. -/
instance instAddCommGroup : AddCommGroup (SRA3Ring R) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd, x.thd + y.thd⟩
  zero := ⟨0, 0, 0⟩
  neg x := ⟨-x.fst, -x.snd, -x.thd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd, x.thd - y.thd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd, n • x.thd⟩
  nsmul_zero _ := SRA3Ring.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := SRA3Ring.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z x := ⟨z • x.fst, z • x.snd, z • x.thd⟩
  zsmul_zero' _ := SRA3Ring.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := SRA3Ring.ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd) (SubNegMonoid.zsmul_succ' n x.thd)
  zsmul_neg' n x := SRA3Ring.ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd) (SubNegMonoid.zsmul_neg' n x.thd)
  add_assoc _ _ _ := SRA3Ring.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SRA3Ring.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := SRA3Ring.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := SRA3Ring.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SRA3Ring.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := SRA3Ring.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp] theorem add_fst (x y : SRA3Ring R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : SRA3Ring R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem add_thd (x y : SRA3Ring R) : (x + y).thd = x.thd + y.thd := rfl
@[simp] theorem zero_fst : (0 : SRA3Ring R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : SRA3Ring R).snd = 0 := rfl
@[simp] theorem zero_thd : (0 : SRA3Ring R).thd = 0 := rfl

/-- Non-unital nonassociative ring structure on `SRA3Ring R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SRA3Ring R) where
  mul x y := ⟨x.fst * y.snd, x.snd * y.snd, x.snd * y.fst⟩
  left_distrib _ _ _ := SRA3Ring.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  right_distrib _ _ _ := SRA3Ring.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_mul _ := SRA3Ring.ext (zero_mul _) (zero_mul _) (zero_mul _)
  mul_zero _ := SRA3Ring.ext (mul_zero _) (mul_zero _) (mul_zero _)

@[simp] theorem mul_fst (x y : SRA3Ring R) : (x * y).fst = x.fst * y.snd := rfl
@[simp] theorem mul_snd (x y : SRA3Ring R) : (x * y).snd = x.snd * y.snd := rfl
@[simp] theorem mul_thd (x y : SRA3Ring R) : (x * y).thd = x.snd * y.fst := rfl

/-- Coordinatewise scalar multiplication by `R` on `SRA3Ring R`. -/
instance instSMul : SMul R (SRA3Ring R) where
  smul r x := ⟨r * x.fst, r * x.snd, r * x.thd⟩

@[simp] theorem smul_fst (r : R) (x : SRA3Ring R) : (r • x).fst = r * x.fst := rfl
@[simp] theorem smul_snd (r : R) (x : SRA3Ring R) : (r • x).snd = r * x.snd := rfl
@[simp] theorem smul_thd (r : R) (x : SRA3Ring R) : (r • x).thd = r * x.thd := rfl

/-- `SRA3Ring R` is right alternative. -/
instance instIsRightAlternative : IsRightAlternative (SRA3Ring R) where
  right_alt x y := by
    apply SRA3Ring.ext <;> simp only [mul_fst, mul_snd, mul_thd] <;> ring

/-- `SRA3Ring R` is a right Bol magma. -/
instance instIsRightBolMagma : IsRightBolMagma (SRA3Ring R) where
  right_bol x y z := by
    apply SRA3Ring.ext <;> simp only [mul_fst, mul_snd, mul_thd] <;> ring

/-- `SRA3Ring R` is strongly right alternative. -/
instance instIsStronglyRightAlternative : IsStronglyRightAlternative (SRA3Ring R) where

/-- `SRA3Ring R` is not left alternative (hence not alternative) whenever `R` is nontrivial. -/
theorem not_isLeftAlternative [Nontrivial R] : ¬ IsLeftAlternative (SRA3Ring R) := by
  intro h
  have h0 := congrArg SRA3Ring.thd (h.left_alt ⟨0, 1, 0⟩ ⟨1, 0, 0⟩)
  simp only [mul_fst, mul_snd, mul_thd, mul_one, mul_zero] at h0
  exact one_ne_zero h0

/-- In `(SRA3Ring (ZMod 3), ○)`, quasiregular elements are closed and non-associative, giving an
explicit non-associative Bol circle loop witness for `corollary_loops_circle`. -/
theorem circle_quasiregular_witness :
    ∃ x y z : SRA3Ring (ZMod 3),
      NonAssocRing.IsQuasiregular x ∧ NonAssocRing.IsQuasiregular y ∧
      NonAssocRing.IsQuasiregular z ∧
      ((x + y + x * y) + z + (x + y + x * y) * z) ≠
        (x + (y + z + y * z) + x * (y + z + y * z)) := by
  refine ⟨⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩,
    NonAssocRing.isQuasiregular_iff.mpr ⟨⟨0, 1, 0⟩, by decide, by decide⟩,
    NonAssocRing.isQuasiregular_iff.mpr ⟨⟨2, 0, 0⟩, by decide, by decide⟩,
    NonAssocRing.isQuasiregular_iff.mpr ⟨⟨0, 1, 0⟩, by decide, by decide⟩, ?_⟩
  decide

end Ring

/-- Finiteness of `SRA3Ring R` when `R` is finite. -/
instance instFinite {R : Type*} [Finite R] : Finite (SRA3Ring R) :=
  Finite.of_equiv (R × R × R)
    { toFun := fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩
      invFun := fun ⟨a, b, c⟩ ↦ (a, b, c)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end SRA3Ring

/-- Unital extension `R ⊕ SRA3Ring R` over a commutative ring `R` with multiplication
`(r, x) * (s, y) = (r * s, r • y + s • x + x * y)`, giving a finite unital strongly right
alternative ring that is neither alternative nor commutative. -/
@[ext]
structure UnitSRA4Ring (R : Type*) where
  /-- Scalar component. -/
  scalar : R
  /-- Ideal component in `SRA3Ring R`. -/
  vec : SRA3Ring R
  deriving DecidableEq

namespace UnitSRA4Ring

section Ring

variable {R : Type*} [CommRing R]

/-- Coordinatewise additive commutative group structure on `UnitSRA4Ring R`. -/
instance instAddCommGroup : AddCommGroup (UnitSRA4Ring R) where
  add x y := ⟨x.scalar + y.scalar, x.vec + y.vec⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.scalar, -x.vec⟩
  sub x y := ⟨x.scalar - y.scalar, x.vec - y.vec⟩
  nsmul n x := ⟨n • x.scalar, n • x.vec⟩
  nsmul_zero _ := UnitSRA4Ring.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := UnitSRA4Ring.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z x := ⟨z • x.scalar, z • x.vec⟩
  zsmul_zero' _ := UnitSRA4Ring.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := UnitSRA4Ring.ext (SubNegMonoid.zsmul_succ' n x.scalar)
    (SubNegMonoid.zsmul_succ' n x.vec)
  zsmul_neg' n x := UnitSRA4Ring.ext (SubNegMonoid.zsmul_neg' n x.scalar)
    (SubNegMonoid.zsmul_neg' n x.vec)
  add_assoc _ _ _ := UnitSRA4Ring.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := UnitSRA4Ring.ext (zero_add _) (zero_add _)
  add_zero _ := UnitSRA4Ring.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := UnitSRA4Ring.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := UnitSRA4Ring.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := UnitSRA4Ring.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp] theorem add_scalar (x y : UnitSRA4Ring R) : (x + y).scalar = x.scalar + y.scalar := rfl
@[simp] theorem add_vec (x y : UnitSRA4Ring R) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem zero_scalar : (0 : UnitSRA4Ring R).scalar = 0 := rfl
@[simp] theorem zero_vec : (0 : UnitSRA4Ring R).vec = 0 := rfl

/-- Unital nonassociative ring structure on `UnitSRA4Ring R`. -/
instance instNonAssocRing : NonAssocRing (UnitSRA4Ring R) where
  one := ⟨1, 0⟩
  mul x y :=
    ⟨x.scalar * y.scalar, x.scalar • y.vec + y.scalar • x.vec + x.vec * y.vec⟩
  one_mul x := UnitSRA4Ring.ext (one_mul x.scalar) <| SRA3Ring.ext
    (by change 1 * x.vec.fst + x.scalar * 0 + 0 * x.vec.snd = x.vec.fst; ring)
    (by change 1 * x.vec.snd + x.scalar * 0 + 0 * x.vec.snd = x.vec.snd; ring)
    (by change 1 * x.vec.thd + x.scalar * 0 + 0 * x.vec.fst = x.vec.thd; ring)
  mul_one x := UnitSRA4Ring.ext (mul_one x.scalar) <| SRA3Ring.ext
    (by change x.scalar * 0 + 1 * x.vec.fst + x.vec.fst * 0 = x.vec.fst; ring)
    (by change x.scalar * 0 + 1 * x.vec.snd + x.vec.snd * 0 = x.vec.snd; ring)
    (by change x.scalar * 0 + 1 * x.vec.thd + x.vec.snd * 0 = x.vec.thd; ring)
  left_distrib x y z := UnitSRA4Ring.ext (mul_add x.scalar y.scalar z.scalar) <| SRA3Ring.ext
    (by change x.scalar * (y.vec.fst + z.vec.fst) + (y.scalar + z.scalar) * x.vec.fst +
          x.vec.fst * (y.vec.snd + z.vec.snd) =
        (x.scalar * y.vec.fst + y.scalar * x.vec.fst + x.vec.fst * y.vec.snd) +
          (x.scalar * z.vec.fst + z.scalar * x.vec.fst + x.vec.fst * z.vec.snd); ring)
    (by change x.scalar * (y.vec.snd + z.vec.snd) + (y.scalar + z.scalar) * x.vec.snd +
          x.vec.snd * (y.vec.snd + z.vec.snd) =
        (x.scalar * y.vec.snd + y.scalar * x.vec.snd + x.vec.snd * y.vec.snd) +
          (x.scalar * z.vec.snd + z.scalar * x.vec.snd + x.vec.snd * z.vec.snd); ring)
    (by change x.scalar * (y.vec.thd + z.vec.thd) + (y.scalar + z.scalar) * x.vec.thd +
          x.vec.snd * (y.vec.fst + z.vec.fst) =
        (x.scalar * y.vec.thd + y.scalar * x.vec.thd + x.vec.snd * y.vec.fst) +
          (x.scalar * z.vec.thd + z.scalar * x.vec.thd + x.vec.snd * z.vec.fst); ring)
  right_distrib x y z := UnitSRA4Ring.ext (add_mul x.scalar y.scalar z.scalar) <| SRA3Ring.ext
    (by change (x.scalar + y.scalar) * z.vec.fst + z.scalar * (x.vec.fst + y.vec.fst) +
          (x.vec.fst + y.vec.fst) * z.vec.snd =
        (x.scalar * z.vec.fst + z.scalar * x.vec.fst + x.vec.fst * z.vec.snd) +
          (y.scalar * z.vec.fst + z.scalar * y.vec.fst + y.vec.fst * z.vec.snd); ring)
    (by change (x.scalar + y.scalar) * z.vec.snd + z.scalar * (x.vec.snd + y.vec.snd) +
          (x.vec.snd + y.vec.snd) * z.vec.snd =
        (x.scalar * z.vec.snd + z.scalar * x.vec.snd + x.vec.snd * z.vec.snd) +
          (y.scalar * z.vec.snd + z.scalar * y.vec.snd + y.vec.snd * z.vec.snd); ring)
    (by change (x.scalar + y.scalar) * z.vec.thd + z.scalar * (x.vec.thd + y.vec.thd) +
          (x.vec.snd + y.vec.snd) * z.vec.fst =
        (x.scalar * z.vec.thd + z.scalar * x.vec.thd + x.vec.snd * z.vec.fst) +
          (y.scalar * z.vec.thd + z.scalar * y.vec.thd + y.vec.snd * z.vec.fst); ring)
  zero_mul x := UnitSRA4Ring.ext (zero_mul x.scalar) <| SRA3Ring.ext
    (by change 0 * x.vec.fst + x.scalar * 0 + 0 * x.vec.snd = 0; ring)
    (by change 0 * x.vec.snd + x.scalar * 0 + 0 * x.vec.snd = 0; ring)
    (by change 0 * x.vec.thd + x.scalar * 0 + 0 * x.vec.fst = 0; ring)
  mul_zero x := UnitSRA4Ring.ext (mul_zero x.scalar) <| SRA3Ring.ext
    (by change x.scalar * 0 + 0 * x.vec.fst + x.vec.fst * 0 = 0; ring)
    (by change x.scalar * 0 + 0 * x.vec.snd + x.vec.snd * 0 = 0; ring)
    (by change x.scalar * 0 + 0 * x.vec.thd + x.vec.snd * 0 = 0; ring)

@[simp] theorem one_scalar : (1 : UnitSRA4Ring R).scalar = 1 := rfl
@[simp] theorem one_vec : (1 : UnitSRA4Ring R).vec = 0 := rfl
@[simp] theorem mul_scalar (x y : UnitSRA4Ring R) : (x * y).scalar = x.scalar * y.scalar := rfl
@[simp] theorem mul_vec_fst (x y : UnitSRA4Ring R) :
    (x * y).vec.fst = x.scalar * y.vec.fst + y.scalar * x.vec.fst + x.vec.fst * y.vec.snd := rfl
@[simp] theorem mul_vec_snd (x y : UnitSRA4Ring R) :
    (x * y).vec.snd = x.scalar * y.vec.snd + y.scalar * x.vec.snd + x.vec.snd * y.vec.snd := rfl
@[simp] theorem mul_vec_thd (x y : UnitSRA4Ring R) :
    (x * y).vec.thd = x.scalar * y.vec.thd + y.scalar * x.vec.thd + x.vec.snd * y.vec.fst := rfl

/-- `UnitSRA4Ring R` is right alternative. -/
instance instIsRightAlternative : IsRightAlternative (UnitSRA4Ring R) where
  right_alt x y := by
    apply UnitSRA4Ring.ext
    · simp only [mul_scalar]; ring
    · apply SRA3Ring.ext <;>
        simp only [mul_scalar, mul_vec_fst, mul_vec_snd, mul_vec_thd] <;> ring

/-- `UnitSRA4Ring R` is a right Bol magma. -/
instance instIsRightBolMagma : IsRightBolMagma (UnitSRA4Ring R) where
  right_bol x y z := by
    apply UnitSRA4Ring.ext
    · simp only [mul_scalar]; ring
    · apply SRA3Ring.ext <;>
        simp only [mul_scalar, mul_vec_fst, mul_vec_snd, mul_vec_thd] <;> ring

/-- `UnitSRA4Ring R` is strongly right alternative. -/
instance instIsStronglyRightAlternative : IsStronglyRightAlternative (UnitSRA4Ring R) where

/-- `UnitSRA4Ring R` is not left alternative (hence not alternative) whenever `R` is nontrivial. -/
theorem not_isLeftAlternative [Nontrivial R] : ¬ IsLeftAlternative (UnitSRA4Ring R) := by
  intro h
  have h0 := congrArg (fun u : UnitSRA4Ring R ↦ u.vec.thd)
    (h.left_alt ⟨0, ⟨0, 1, 0⟩⟩ ⟨0, ⟨1, 0, 0⟩⟩)
  simp only [mul_scalar, mul_vec_fst, mul_vec_snd, mul_vec_thd, zero_mul, one_mul, mul_zero,
    zero_add, add_zero] at h0
  exact one_ne_zero h0

/-- In `UnitSRA4Ring (ZMod 3)`, the unit group `(𝒰(R), ·)` contains non-associative elements,
establishing non-vacuity and non-degeneracy of `corollary_loops_units` and `theorem_closed`. -/
theorem unit_loop_nonassociative_witness :
    ∃ x y z : UnitSRA4Ring (ZMod 3),
      x ∈ NonAssocRing.twoSidedUnits (UnitSRA4Ring (ZMod 3)) ∧
      y ∈ NonAssocRing.twoSidedUnits (UnitSRA4Ring (ZMod 3)) ∧
      z ∈ NonAssocRing.twoSidedUnits (UnitSRA4Ring (ZMod 3)) ∧
      (x * y) * z ≠ x * (y * z) := by
  refine ⟨⟨1, ⟨0, 1, 0⟩⟩, ⟨1, ⟨1, 0, 0⟩⟩, ⟨1, ⟨0, 1, 0⟩⟩,
    NonAssocRing.mem_twoSidedUnits_iff.mpr ⟨⟨1, ⟨0, 1, 0⟩⟩, by decide, by decide⟩,
    NonAssocRing.mem_twoSidedUnits_iff.mpr ⟨⟨1, ⟨2, 0, 0⟩⟩, by decide, by decide⟩,
    NonAssocRing.mem_twoSidedUnits_iff.mpr ⟨⟨1, ⟨0, 1, 0⟩⟩, by decide, by decide⟩, ?_⟩
  decide

end Ring

/-- Finiteness of `UnitSRA4Ring R` when `R` is finite. -/
instance instFinite {R : Type*} [Finite R] : Finite (UnitSRA4Ring R) :=
  Finite.of_equiv (R × SRA3Ring R)
    { toFun := fun ⟨s, v⟩ ↦ ⟨s, v⟩
      invFun := fun ⟨s, v⟩ ↦ (s, v)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end UnitSRA4Ring

/-- `TauCeti.Octonion ℤ` gives an infinite nonassociative alternative ring witness for
`corollary_moufang_units`. -/
theorem octonion_int_witness :
    ∃ x y z : TauCeti.Octonion ℤ,
      x ∈ NonAssocRing.twoSidedUnits (TauCeti.Octonion ℤ) ∧
      y ∈ NonAssocRing.twoSidedUnits (TauCeti.Octonion ℤ) ∧
      z ∈ NonAssocRing.twoSidedUnits (TauCeti.Octonion ℤ) ∧
      (x * y) * z ≠ x * (y * z) := by
  let x : TauCeti.Octonion ℤ := ⟨1, 1, ![1, 0, 0], 0⟩
  let y : TauCeti.Octonion ℤ := ⟨1, 1, 0, ![1, 0, 0]⟩
  let z : TauCeti.Octonion ℤ := ⟨1, 1, ![0, 1, 0], 0⟩
  have hunit : ∀ t : TauCeti.Octonion ℤ, IsUnit (TauCeti.Octonion.norm t) →
      t ∈ NonAssocRing.twoSidedUnits (TauCeti.Octonion ℤ) :=
    fun t ht ↦ NonAssocRing.mem_twoSidedUnits_iff.mpr
      ⟨TauCeti.Octonion.invOfUnitNorm t ht,
        TauCeti.Octonion.invOfUnitNorm_mul t ht, TauCeti.Octonion.mul_invOfUnitNorm t ht⟩
  refine ⟨x, y, z,
    hunit x (by simp [TauCeti.Octonion.norm_def, x]),
    hunit y (by simp [TauCeti.Octonion.norm_def, y]),
    hunit z (by simp [TauCeti.Octonion.norm_def, z]), ?_⟩
  intro heq
  have h1 := congrArg (fun t : TauCeti.Octonion ℤ ↦ t.v 1) heq
  simp only [x, y, z, TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
    TauCeti.Octonion.mul_w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    map_zero, LinearMap.zero_apply, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
    Matrix.dotProduct_of_isEmpty, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero] at h1
  omega

/-- In `TauCeti.Octonion ℤ`, quasiregular elements under circle multiplication `○` are genuinely
non-associative, witnessing non-vacuity and non-degeneracy of `corollary_moufang_circle`. -/
theorem octonion_int_circle_witness :
    ∃ x y z : TauCeti.Octonion ℤ,
      NonAssocRing.IsQuasiregular x ∧ NonAssocRing.IsQuasiregular y ∧
      NonAssocRing.IsQuasiregular z ∧
      ((x + y + x * y) + z + (x + y + x * y) * z) ≠
        (x + (y + z + y * z) + x * (y + z + y * z)) := by
  obtain ⟨u, v, w, hu, hv, hw, hne⟩ := octonion_int_witness
  have hqr : ∀ t : TauCeti.Octonion ℤ,
      t ∈ NonAssocRing.twoSidedUnits (TauCeti.Octonion ℤ) →
      NonAssocRing.IsQuasiregular (t - 1) := by
    intro t ht
    obtain ⟨t', ht't, htt'⟩ := NonAssocRing.mem_twoSidedUnits_iff.mp ht
    refine NonAssocRing.isQuasiregular_iff.mpr ⟨t' - 1, ?_, ?_⟩
    · calc
        (t - 1) + (t' - 1) + (t - 1) * (t' - 1) = t * t' - 1 := by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = 0 := sub_eq_zero.mpr htt'
    · calc
        (t' - 1) + (t - 1) + (t' - 1) * (t - 1) = t' * t - 1 := by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = 0 := sub_eq_zero.mpr ht't
  have hcirc : ∀ a b : TauCeti.Octonion ℤ,
      (a - 1) + (b - 1) + (a - 1) * (b - 1) = a * b - 1 := fun a b ↦ by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  refine ⟨u - 1, v - 1, w - 1, hqr u hu, hqr v hv, hqr w hw, ?_⟩
  rw [hcirc u v, hcirc (u * v) w, hcirc v w, hcirc u (v * w)]
  intro heq
  exact hne (sub_left_inj.mp heq)

end Witnesses

end Papers.arxiv_math_0508005
