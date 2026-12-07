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

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Elliptic-Parabolic-Hyperbolic Clifford Algebras, Conjugation, and Vector Plane

This module formalizes the Clifford-algebraic foundations of Vladimir V. Kisil's
*Erlangen Program at Large--1: Geometry of Invariants* (`arXiv:math/0512416`, §2.1) under
standard Lean axioms:

1. **Elliptic, parabolic, and hyperbolic Clifford algebras**: the binary quadratic form
   `ephForm R σ` sending `(x₀, x₁) ↦ -x₀² + σ x₁²` over any commutative ring `R`, its genuine
   Clifford algebra `EPHClifford R σ := CliffordAlgebra (ephForm R σ)` with generators `e₀`, `e₁`,
   and `e₀₁ = e₀ * e₁`, and its characteristic-free 4D coordinate model `CliffordCoord R σ` and
   `R`-algebra equivalence `ephCliffordAlgEquiv`.
2. **Even subalgebra isomorphisms**: `evenEllipticAlgEquiv` (`σ = -1` over `ℝ` to `ℂ`),
   `evenParabolicAlgEquiv` (`σ = 0` to `DualNumber R`), `evenHyperbolicAlgEquiv` (`σ = 1` to
   `SplitComplex R` over any `CommRing R`), and `evenHyperbolicNullAlgEquiv` (to `R × R` when
   `2` is invertible).
3. **Clifford conjugation, norm, right quotient, and vector plane**: `cliffConj`, `cliffNormSq`,
   `cliffInv`, non-commutative right division `cliffDiv` (with right cancellation and a left
   non-cancellation witness), and the vector embedding `planeVec`.

## Main declarations

- `Papers.arxiv_math_0512416.ephForm`, `Papers.arxiv_math_0512416.EPHClifford`,
  `Papers.arxiv_math_0512416.e₀`, `Papers.arxiv_math_0512416.e₁`,
  `Papers.arxiv_math_0512416.e₀₁`, `Papers.arxiv_math_0512416.e₀₁_def`,
  `Papers.arxiv_math_0512416.e₀_mul_e₁_add_e₁_mul_e₀`.
- `Papers.arxiv_math_0512416.CliffordCoord`,
  `Papers.arxiv_math_0512416.ephCliffordAlgEquiv`,
  `Papers.arxiv_math_0512416.cliffRe`, `Papers.arxiv_math_0512416.cliffE0`,
  `Papers.arxiv_math_0512416.cliffE1`, `Papers.arxiv_math_0512416.cliffE01`,
  `Papers.arxiv_math_0512416.ephClifford_ext`.
- `Papers.arxiv_math_0512416.evenUnit`, `Papers.arxiv_math_0512416.evenEllipticAlgEquiv`,
  `Papers.arxiv_math_0512416.evenParabolicAlgEquiv`,
  `Papers.arxiv_math_0512416.evenHyperbolicAlgEquiv`,
  `Papers.arxiv_math_0512416.evenHyperbolicNullAlgEquiv`.
- `Papers.arxiv_math_0512416.cliffConj`, `Papers.arxiv_math_0512416.cliffNormSq`,
  `Papers.arxiv_math_0512416.cliffInv`, `Papers.arxiv_math_0512416.cliffDiv`,
  `Papers.arxiv_math_0512416.planeVec`.

## Source correspondence

- `parabolic1.tex`, §2.1.

## Formalization notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_math_0512416

/-! ### 1. Genuine Clifford Algebra `Cl(σ)` and 4D Coordinate Isomorphism -/

section CliffordAlgebra

/-- The binary quadratic form `(x₀, x₁) ↦ -x₀² + σ x₁²` on `Fin 2 → R` defining elliptic
(`σ = -1`), parabolic (`σ = 0`), and hyperbolic (`σ = 1`) Clifford algebras (Convention 2.1,
`parabolic1.tex:1121`). -/
def ephForm (R : Type*) [CommRing R] (σ : R) : QuadraticForm R (Fin 2 → R) :=
  -(QuadraticMap.sq.comp (LinearMap.proj (0 : Fin 2))) +
    σ • (QuadraticMap.sq.comp (LinearMap.proj (1 : Fin 2)))

@[simp]
theorem ephForm_apply {R : Type*} [CommRing R] (σ : R) (x : Fin 2 → R) :
    ephForm R σ x = -(x 0 ^ 2) + σ * x 1 ^ 2 := by
  simp [ephForm, sq]

@[simp]
theorem ephForm_polar_basis {R : Type*} [CommRing R] (σ : R) :
    QuadraticMap.polar (ephForm R σ) ![1, 0] ![0, 1] = 0 := by
  simp [QuadraticMap.polar]

/-- The elliptic-parabolic-hyperbolic Clifford algebra `Cl(σ)` over `R` (Convention 2.1,
`parabolic1.tex:1121`). -/
abbrev EPHClifford (R : Type*) [CommRing R] (σ : R) : Type _ :=
  CliffordAlgebra (ephForm R σ)

/-- First Clifford generator `e₀ = ι(1, 0)` satisfying `e₀² = -1`. -/
def e₀ (R : Type*) [CommRing R] (σ : R) : EPHClifford R σ :=
  CliffordAlgebra.ι (ephForm R σ) ![1, 0]

/-- Second Clifford generator `e₁ = ι(0, 1)` satisfying `e₁² = σ`. -/
def e₁ (R : Type*) [CommRing R] (σ : R) : EPHClifford R σ :=
  CliffordAlgebra.ι (ephForm R σ) ![0, 1]

/-- Bivector basis element `e₀₁ = e₀ * e₁`. -/
def e₀₁ (R : Type*) [CommRing R] (σ : R) : EPHClifford R σ :=
  e₀ R σ * e₁ R σ

theorem e₀_def (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ = CliffordAlgebra.ι (ephForm R σ) ![1, 0] := by rfl

theorem e₁_def (R : Type*) [CommRing R] (σ : R) :
    e₁ R σ = CliffordAlgebra.ι (ephForm R σ) ![0, 1] := by rfl

theorem e₀₁_def (R : Type*) [CommRing R] (σ : R) :
    e₀₁ R σ = e₀ R σ * e₁ R σ := by rfl

/-- Generator square relation `e₀² = -1` (Eq. (2.1), `parabolic1.tex:1144`). -/
@[simp]
theorem e₀_mul_e₀ (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ * e₀ R σ = -1 := by
  rw [e₀, CliffordAlgebra.ι_sq_scalar]
  simp

@[simp]
theorem e₀_sq (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ ^ 2 = -1 := by
  rw [sq, e₀_mul_e₀]

/-- Generator square relation `e₁² = σ` (Eq. (2.1), `parabolic1.tex:1144`). -/
@[simp]
theorem e₁_mul_e₁ (R : Type*) [CommRing R] (σ : R) :
    e₁ R σ * e₁ R σ = algebraMap R (EPHClifford R σ) σ := by
  rw [e₁, CliffordAlgebra.ι_sq_scalar]
  simp

@[simp]
theorem e₁_sq (R : Type*) [CommRing R] (σ : R) :
    e₁ R σ ^ 2 = algebraMap R (EPHClifford R σ) σ := by
  rw [sq, e₁_mul_e₁]

/-- Anticommutation relation `e₀ e₁ + e₁ e₀ = 0` (Eq. (2.1),
`parabolic1.tex:1144`). -/
theorem e₀_mul_e₁_add_e₁_mul_e₀ (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ * e₁ R σ + e₁ R σ * e₀ R σ = 0 := by
  rw [e₀, e₁, CliffordAlgebra.ι_mul_ι_add_swap, ephForm_polar_basis, map_zero]

theorem e₀_mul_e₁_eq_neg_e₁_mul_e₀ (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ * e₁ R σ = -(e₁ R σ * e₀ R σ) :=
  eq_neg_of_add_eq_zero_left (e₀_mul_e₁_add_e₁_mul_e₀ R σ)

@[simp]
theorem e₁_mul_e₀_eq_neg_e₀₁ (R : Type*) [CommRing R] (σ : R) :
    e₁ R σ * e₀ R σ = -e₀₁ R σ := by
  rw [e₀₁, e₀_mul_e₁_eq_neg_e₁_mul_e₀, neg_neg]

@[simp]
theorem e₀_mul_e₀₁ (R : Type*) [CommRing R] (σ : R) :
    e₀ R σ * e₀₁ R σ = -e₁ R σ := by
  rw [e₀₁, ← mul_assoc, e₀_mul_e₀, neg_one_mul]

@[simp]
theorem e₀₁_mul_e₀ (R : Type*) [CommRing R] (σ : R) :
    e₀₁ R σ * e₀ R σ = e₁ R σ := by
  calc
    e₀₁ R σ * e₀ R σ = e₀ R σ * (e₁ R σ * e₀ R σ) := by rw [e₀₁, mul_assoc]
    _ = -(e₀ R σ * e₀₁ R σ) := by rw [e₁_mul_e₀_eq_neg_e₀₁, mul_neg]
    _ = e₁ R σ := by rw [e₀_mul_e₀₁, neg_neg]

@[simp]
theorem e₁_mul_e₀₁ (R : Type*) [CommRing R] (σ : R) :
    e₁ R σ * e₀₁ R σ = -(σ • e₀ R σ) := by
  calc
    e₁ R σ * (e₀ R σ * e₁ R σ) = (e₁ R σ * e₀ R σ) * e₁ R σ := (mul_assoc _ _ _).symm
    _ = -(e₀ R σ * (e₁ R σ * e₁ R σ)) := by
      rw [e₁_mul_e₀_eq_neg_e₀₁, e₀₁, neg_mul, mul_assoc]
    _ = -(σ • e₀ R σ) := by
      rw [e₁_mul_e₁, ← Algebra.commutes, ← Algebra.smul_def]

@[simp]
theorem e₀₁_mul_e₁ (R : Type*) [CommRing R] (σ : R) :
    e₀₁ R σ * e₁ R σ = σ • e₀ R σ := by
  rw [e₀₁, mul_assoc, e₁_mul_e₁, ← Algebra.commutes, ← Algebra.smul_def]

@[simp]
theorem e₀₁_mul_e₀₁ (R : Type*) [CommRing R] (σ : R) :
    e₀₁ R σ * e₀₁ R σ = algebraMap R (EPHClifford R σ) σ := by
  calc
    e₀₁ R σ * (e₀ R σ * e₁ R σ) = (e₀₁ R σ * e₀ R σ) * e₁ R σ := (mul_assoc _ _ _).symm
    _ = e₁ R σ * e₁ R σ := by rw [e₀₁_mul_e₀]
    _ = algebraMap R (EPHClifford R σ) σ := e₁_mul_e₁ R σ

@[simp]
theorem e₀₁_sq (R : Type*) [CommRing R] (σ : R) :
    e₀₁ R σ ^ 2 = algebraMap R (EPHClifford R σ) σ := by
  rw [sq, e₀₁_mul_e₀₁]

theorem e₁_mul_e₀_sq (R : Type*) [CommRing R] (σ : R) :
    (e₁ R σ * e₀ R σ) ^ 2 = algebraMap R (EPHClifford R σ) σ := by
  rw [e₁_mul_e₀_eq_neg_e₀₁, neg_sq, e₀₁_sq]

theorem ι_eq_smul_e₀_add_smul_e₁ {R : Type*} [CommRing R] (σ : R) (v : Fin 2 → R) :
    CliffordAlgebra.ι (ephForm R σ) v = v 0 • e₀ R σ + v 1 • e₁ R σ := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, ← e₀_def, ← e₁_def]

/-- Explicit 4-coordinate `R`-algebra model `re + c₀ e₀ + c₁ e₁ + c₀₁ e₀₁` of `Cl(σ)`. -/
@[ext]
structure CliffordCoord (R : Type*) (σ : R) where
  /-- Scalar (`1`) coordinate. -/
  re : R
  /-- First vector (`e₀`) coordinate. -/
  c₀ : R
  /-- Second vector (`e₁`) coordinate. -/
  c₁ : R
  /-- Bivector (`e₀₁ = e₀ e₁`) coordinate. -/
  c₀₁ : R
  deriving DecidableEq

namespace CliffordCoord

section CommRing

variable {R : Type*} [CommRing R] {σ : R}

instance : Zero (CliffordCoord R σ) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (CliffordCoord R σ) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (CliffordCoord R σ) :=
  ⟨fun x y => ⟨x.re + y.re, x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₀₁ + y.c₀₁⟩⟩
instance : Neg (CliffordCoord R σ) :=
  ⟨fun x => ⟨-x.re, -x.c₀, -x.c₁, -x.c₀₁⟩⟩
instance : Sub (CliffordCoord R σ) :=
  ⟨fun x y => ⟨x.re - y.re, x.c₀ - y.c₀, x.c₁ - y.c₁, x.c₀₁ - y.c₀₁⟩⟩
instance : SMul ℕ (CliffordCoord R σ) :=
  ⟨fun n x => ⟨n • x.re, n • x.c₀, n • x.c₁, n • x.c₀₁⟩⟩
instance : SMul ℤ (CliffordCoord R σ) :=
  ⟨fun n x => ⟨n • x.re, n • x.c₀, n • x.c₁, n • x.c₀₁⟩⟩
instance : SMul R (CliffordCoord R σ) :=
  ⟨fun r x => ⟨r * x.re, r * x.c₀, r * x.c₁, r * x.c₀₁⟩⟩
instance : Mul (CliffordCoord R σ) :=
  ⟨fun x y =>
    ⟨x.re * y.re - x.c₀ * y.c₀ + σ * x.c₁ * y.c₁ + σ * x.c₀₁ * y.c₀₁,
     x.re * y.c₀ + x.c₀ * y.re - σ * x.c₁ * y.c₀₁ + σ * x.c₀₁ * y.c₁,
     x.re * y.c₁ - x.c₀ * y.c₀₁ + x.c₁ * y.re + x.c₀₁ * y.c₀,
     x.re * y.c₀₁ + x.c₀ * y.c₁ - x.c₁ * y.c₀ + x.c₀₁ * y.re⟩⟩

@[simp] theorem zero_re : (0 : CliffordCoord R σ).re = 0 := by rfl
@[simp] theorem zero_c₀ : (0 : CliffordCoord R σ).c₀ = 0 := by rfl
@[simp] theorem zero_c₁ : (0 : CliffordCoord R σ).c₁ = 0 := by rfl
@[simp] theorem zero_c₀₁ : (0 : CliffordCoord R σ).c₀₁ = 0 := by rfl
@[simp] theorem one_re : (1 : CliffordCoord R σ).re = 1 := by rfl
@[simp] theorem one_c₀ : (1 : CliffordCoord R σ).c₀ = 0 := by rfl
@[simp] theorem one_c₁ : (1 : CliffordCoord R σ).c₁ = 0 := by rfl
@[simp] theorem one_c₀₁ : (1 : CliffordCoord R σ).c₀₁ = 0 := by rfl
@[simp] theorem add_re (x y : CliffordCoord R σ) : (x + y).re = x.re + y.re := by rfl
@[simp] theorem add_c₀ (x y : CliffordCoord R σ) : (x + y).c₀ = x.c₀ + y.c₀ := by rfl
@[simp] theorem add_c₁ (x y : CliffordCoord R σ) : (x + y).c₁ = x.c₁ + y.c₁ := by rfl
@[simp] theorem add_c₀₁ (x y : CliffordCoord R σ) : (x + y).c₀₁ = x.c₀₁ + y.c₀₁ := by rfl
@[simp] theorem neg_re (x : CliffordCoord R σ) : (-x).re = -x.re := by rfl
@[simp] theorem neg_c₀ (x : CliffordCoord R σ) : (-x).c₀ = -x.c₀ := by rfl
@[simp] theorem neg_c₁ (x : CliffordCoord R σ) : (-x).c₁ = -x.c₁ := by rfl
@[simp] theorem neg_c₀₁ (x : CliffordCoord R σ) : (-x).c₀₁ = -x.c₀₁ := by rfl
@[simp] theorem sub_re (x y : CliffordCoord R σ) : (x - y).re = x.re - y.re := by rfl
@[simp] theorem sub_c₀ (x y : CliffordCoord R σ) : (x - y).c₀ = x.c₀ - y.c₀ := by rfl
@[simp] theorem sub_c₁ (x y : CliffordCoord R σ) : (x - y).c₁ = x.c₁ - y.c₁ := by rfl
@[simp] theorem sub_c₀₁ (x y : CliffordCoord R σ) : (x - y).c₀₁ = x.c₀₁ - y.c₀₁ := by rfl
@[simp] theorem smul_re (r : R) (x : CliffordCoord R σ) : (r • x).re = r * x.re := by rfl
@[simp] theorem smul_c₀ (r : R) (x : CliffordCoord R σ) : (r • x).c₀ = r * x.c₀ := by rfl
@[simp] theorem smul_c₁ (r : R) (x : CliffordCoord R σ) : (r • x).c₁ = r * x.c₁ := by rfl
@[simp] theorem smul_c₀₁ (r : R) (x : CliffordCoord R σ) : (r • x).c₀₁ = r * x.c₀₁ := by rfl
@[simp] theorem mul_re (x y : CliffordCoord R σ) :
    (x * y).re = x.re * y.re - x.c₀ * y.c₀ + σ * x.c₁ * y.c₁ + σ * x.c₀₁ * y.c₀₁ := by rfl
@[simp] theorem mul_c₀ (x y : CliffordCoord R σ) :
    (x * y).c₀ = x.re * y.c₀ + x.c₀ * y.re - σ * x.c₁ * y.c₀₁ + σ * x.c₀₁ * y.c₁ := by rfl
@[simp] theorem mul_c₁ (x y : CliffordCoord R σ) :
    (x * y).c₁ = x.re * y.c₁ - x.c₀ * y.c₀₁ + x.c₁ * y.re + x.c₀₁ * y.c₀ := by rfl
@[simp] theorem mul_c₀₁ (x y : CliffordCoord R σ) :
    (x * y).c₀₁ = x.re * y.c₀₁ + x.c₀ * y.c₁ - x.c₁ * y.c₀ + x.c₀₁ * y.re := by rfl

instance : Ring (CliffordCoord R σ) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

instance : SMulCommClass R (CliffordCoord R σ) (CliffordCoord R σ) where
  smul_comm r x y := by ext <;> simp <;> ring

instance : IsScalarTower R (CliffordCoord R σ) (CliffordCoord R σ) where
  smul_assoc r x y := by ext <;> simp <;> ring

instance : Module R (CliffordCoord R σ) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance : Algebra R (CliffordCoord R σ) :=
  Algebra.ofModule (fun r x y => smul_mul_assoc r x y) (fun r x y => mul_smul_comm r x y)

@[simp] theorem algebraMap_apply (r : R) :
    algebraMap R (CliffordCoord R σ) r = ⟨r, 0, 0, 0⟩ := by
  change r • (1 : CliffordCoord R σ) = _
  ext <;> simp

end CommRing

end CliffordCoord

/-- Canonical `R`-algebra map from `EPHClifford R σ` to `CliffordCoord R σ`. -/
def toCliffordCoord (R : Type*) [CommRing R] (σ : R) :
    EPHClifford R σ →ₐ[R] CliffordCoord R σ :=
  CliffordAlgebra.lift (ephForm R σ)
    ⟨{ toFun := fun v => ⟨0, v 0, v 1, 0⟩
       map_add' := fun u v => by ext <;> simp
       map_smul' := fun r v => by ext <;> simp },
     fun v => by ext <;> simp <;> ring⟩

@[simp]
theorem toCliffordCoord_ι {R : Type*} [CommRing R] (σ : R) (v : Fin 2 → R) :
    toCliffordCoord R σ (CliffordAlgebra.ι (ephForm R σ) v) = ⟨0, v 0, v 1, 0⟩ :=
  CliffordAlgebra.lift_ι_apply _ _ v

@[simp]
theorem toCliffordCoord_e₀ {R : Type*} [CommRing R] (σ : R) :
    toCliffordCoord R σ (e₀ R σ) = ⟨0, 1, 0, 0⟩ := by simp [e₀]

@[simp]
theorem toCliffordCoord_e₁ {R : Type*} [CommRing R] (σ : R) :
    toCliffordCoord R σ (e₁ R σ) = ⟨0, 0, 1, 0⟩ := by simp [e₁]

@[simp]
theorem toCliffordCoord_e₀₁ {R : Type*} [CommRing R] (σ : R) :
    toCliffordCoord R σ (e₀₁ R σ) = ⟨0, 0, 0, 1⟩ := by
  rw [e₀₁, map_mul, toCliffordCoord_e₀, toCliffordCoord_e₁]
  ext <;> simp

/-- Canonical `R`-linear map embedding `CliffordCoord R σ` into `EPHClifford R σ`. -/
def ofCliffordCoordLinear (R : Type*) [CommRing R] (σ : R) :
    CliffordCoord R σ →ₗ[R] EPHClifford R σ where
  toFun c := algebraMap R (EPHClifford R σ) c.re + c.c₀ • e₀ R σ +
    c.c₁ • e₁ R σ + c.c₀₁ • e₀₁ R σ
  map_add' x y := by
    simp only [CliffordCoord.add_re, CliffordCoord.add_c₀, CliffordCoord.add_c₁,
      CliffordCoord.add_c₀₁, map_add, add_smul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
    rfl

/-- Canonical `R`-algebra map from `CliffordCoord R σ` to `EPHClifford R σ`. -/
def ofCliffordCoord (R : Type*) [CommRing R] (σ : R) :
    CliffordCoord R σ →ₐ[R] EPHClifford R σ :=
  AlgHom.ofLinearMap (ofCliffordCoordLinear R σ)
    (by simp [ofCliffordCoordLinear])
    (fun x y => by
      simp only [ofCliffordCoordLinear, LinearMap.coe_mk, AddHom.coe_mk,
        Algebra.algebraMap_eq_smul_one]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        e₀_mul_e₀, e₁_mul_e₁, e₀_mul_e₀₁, e₀₁_mul_e₀, e₁_mul_e₀₁, e₀₁_mul_e₁, e₀₁_mul_e₀₁,
        e₁_mul_e₀_eq_neg_e₀₁, ← e₀₁_def, Algebra.algebraMap_eq_smul_one, smul_neg,
        CliffordCoord.mul_re, CliffordCoord.mul_c₀, CliffordCoord.mul_c₁, CliffordCoord.mul_c₀₁]
      module)

@[simp]
theorem ofCliffordCoord_apply {R : Type*} [CommRing R] (σ : R) (c : CliffordCoord R σ) :
    ofCliffordCoord R σ c =
      algebraMap R (EPHClifford R σ) c.re + c.c₀ • e₀ R σ +
        c.c₁ • e₁ R σ + c.c₀₁ • e₀₁ R σ := by rfl

theorem toCliffordCoord_ofCliffordCoord {R : Type*} [CommRing R] (σ : R)
    (c : CliffordCoord R σ) :
    toCliffordCoord R σ (ofCliffordCoord R σ c) = c := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

theorem ofCliffordCoord_toCliffordCoord {R : Type*} [CommRing R] (σ : R)
    (x : EPHClifford R σ) :
    ofCliffordCoord R σ (toCliffordCoord R σ x) = x := by
  suffices (ofCliffordCoord R σ).comp (toCliffordCoord R σ) = AlgHom.id R (EPHClifford R σ) from
    DFunLike.congr_fun this x
  apply CliffordAlgebra.hom_ext
  ext v
  simp [ι_eq_smul_e₀_add_smul_e₁]

/-- Characteristic-free `R`-algebra isomorphism between `EPHClifford R σ` and
`CliffordCoord R σ`. -/
def ephCliffordAlgEquiv (R : Type*) [CommRing R] (σ : R) :
    EPHClifford R σ ≃ₐ[R] CliffordCoord R σ :=
  AlgEquiv.ofAlgHom (toCliffordCoord R σ) (ofCliffordCoord R σ)
    (AlgHom.ext <| toCliffordCoord_ofCliffordCoord σ)
    (AlgHom.ext <| ofCliffordCoord_toCliffordCoord σ)

@[simp]
theorem ephCliffordAlgEquiv_apply {R : Type*} [CommRing R] (σ : R) (x : EPHClifford R σ) :
    ephCliffordAlgEquiv R σ x = toCliffordCoord R σ x := by rfl

@[simp]
theorem ephCliffordAlgEquiv_symm_apply {R : Type*} [CommRing R] (σ : R) (c : CliffordCoord R σ) :
    (ephCliffordAlgEquiv R σ).symm c = ofCliffordCoord R σ c := by rfl

/-- Scalar (`1`) coordinate linear projection on `EPHClifford R σ`. -/
def cliffRe {R : Type*} [CommRing R] {σ : R} : EPHClifford R σ →ₗ[R] R where
  toFun x := (toCliffordCoord R σ x).re
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- First generator (`e₀`) coordinate linear projection on `EPHClifford R σ`. -/
def cliffE0 {R : Type*} [CommRing R] {σ : R} : EPHClifford R σ →ₗ[R] R where
  toFun x := (toCliffordCoord R σ x).c₀
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Second generator (`e₁`) coordinate linear projection on `EPHClifford R σ`. -/
def cliffE1 {R : Type*} [CommRing R] {σ : R} : EPHClifford R σ →ₗ[R] R where
  toFun x := (toCliffordCoord R σ x).c₁
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Bivector (`e₀₁`) coordinate linear projection on `EPHClifford R σ`. -/
def cliffE01 {R : Type*} [CommRing R] {σ : R} : EPHClifford R σ →ₗ[R] R where
  toFun x := (toCliffordCoord R σ x).c₀₁
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem cliffRe_one {R : Type*} [CommRing R] {σ : R} :
    cliffRe (1 : EPHClifford R σ) = 1 := by simp [cliffRe]
@[simp] theorem cliffE0_one {R : Type*} [CommRing R] {σ : R} :
    cliffE0 (1 : EPHClifford R σ) = 0 := by simp [cliffE0]
@[simp] theorem cliffE1_one {R : Type*} [CommRing R] {σ : R} :
    cliffE1 (1 : EPHClifford R σ) = 0 := by simp [cliffE1]
@[simp] theorem cliffE01_one {R : Type*} [CommRing R] {σ : R} :
    cliffE01 (1 : EPHClifford R σ) = 0 := by simp [cliffE01]

@[simp] theorem cliffRe_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffRe (algebraMap R (EPHClifford R σ) r) = r := by simp [cliffRe]
@[simp] theorem cliffE0_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffE0 (algebraMap R (EPHClifford R σ) r) = 0 := by simp [cliffE0]
@[simp] theorem cliffE1_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffE1 (algebraMap R (EPHClifford R σ) r) = 0 := by simp [cliffE1]
@[simp] theorem cliffE01_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffE01 (algebraMap R (EPHClifford R σ) r) = 0 := by simp [cliffE01]

@[simp] theorem cliffRe_e₀ {R : Type*} [CommRing R] {σ : R} : cliffRe (e₀ R σ) = 0 := by
  simp [cliffRe]
@[simp] theorem cliffE0_e₀ {R : Type*} [CommRing R] {σ : R} : cliffE0 (e₀ R σ) = 1 := by
  simp [cliffE0]
@[simp] theorem cliffE1_e₀ {R : Type*} [CommRing R] {σ : R} : cliffE1 (e₀ R σ) = 0 := by
  simp [cliffE1]
@[simp] theorem cliffE01_e₀ {R : Type*} [CommRing R] {σ : R} : cliffE01 (e₀ R σ) = 0 := by
  simp [cliffE01]

@[simp] theorem cliffRe_e₁ {R : Type*} [CommRing R] {σ : R} : cliffRe (e₁ R σ) = 0 := by
  simp [cliffRe]
@[simp] theorem cliffE0_e₁ {R : Type*} [CommRing R] {σ : R} : cliffE0 (e₁ R σ) = 0 := by
  simp [cliffE0]
@[simp] theorem cliffE1_e₁ {R : Type*} [CommRing R] {σ : R} : cliffE1 (e₁ R σ) = 1 := by
  simp [cliffE1]
@[simp] theorem cliffE01_e₁ {R : Type*} [CommRing R] {σ : R} : cliffE01 (e₁ R σ) = 0 := by
  simp [cliffE01]

@[simp] theorem cliffRe_e₀₁ {R : Type*} [CommRing R] {σ : R} : cliffRe (e₀₁ R σ) = 0 := by
  simp [cliffRe]
@[simp] theorem cliffE0_e₀₁ {R : Type*} [CommRing R] {σ : R} : cliffE0 (e₀₁ R σ) = 0 := by
  simp [cliffE0]
@[simp] theorem cliffE1_e₀₁ {R : Type*} [CommRing R] {σ : R} : cliffE1 (e₀₁ R σ) = 0 := by
  simp [cliffE1]
@[simp] theorem cliffE01_e₀₁ {R : Type*} [CommRing R] {σ : R} : cliffE01 (e₀₁ R σ) = 1 := by
  simp [cliffE01]

@[simp]
theorem cliffRe_pow_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) (n : ℕ) :
    cliffRe (algebraMap R (EPHClifford R σ) r ^ n) = r ^ n := by
  rw [← map_pow, cliffRe_algebraMap]

@[simp]
theorem cliffE0_pow_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) (n : ℕ) :
    cliffE0 (algebraMap R (EPHClifford R σ) r ^ n) = 0 := by
  rw [← map_pow, cliffE0_algebraMap]

@[simp]
theorem cliffE1_pow_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) (n : ℕ) :
    cliffE1 (algebraMap R (EPHClifford R σ) r ^ n) = 0 := by
  rw [← map_pow, cliffE1_algebraMap]

@[simp]
theorem cliffE01_pow_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) (n : ℕ) :
    cliffE01 (algebraMap R (EPHClifford R σ) r ^ n) = 0 := by
  rw [← map_pow, cliffE01_algebraMap]

@[simp]
theorem cliffRe_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffRe (x * y) = cliffRe x * cliffRe y - cliffE0 x * cliffE0 y +
      σ * cliffE1 x * cliffE1 y + σ * cliffE01 x * cliffE01 y := by
  simp [cliffRe, cliffE0, cliffE1, cliffE01]

@[simp]
theorem cliffE0_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffE0 (x * y) = cliffRe x * cliffE0 y + cliffE0 x * cliffRe y -
      σ * cliffE1 x * cliffE01 y + σ * cliffE01 x * cliffE1 y := by
  simp [cliffRe, cliffE0, cliffE1, cliffE01]

@[simp]
theorem cliffE1_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffE1 (x * y) = cliffRe x * cliffE1 y - cliffE0 x * cliffE01 y +
      cliffE1 x * cliffRe y + cliffE01 x * cliffE0 y := by
  simp [cliffRe, cliffE0, cliffE1, cliffE01]

@[simp]
theorem cliffE01_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffE01 (x * y) = cliffRe x * cliffE01 y + cliffE0 x * cliffE1 y -
      cliffE1 x * cliffE0 y + cliffE01 x * cliffRe y := by
  simp [cliffRe, cliffE0, cliffE1, cliffE01]

/-- Coordinate decomposition of any element in `EPHClifford R σ`. -/
theorem ephClifford_eq_coords {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    x = algebraMap R (EPHClifford R σ) (cliffRe x) + cliffE0 x • e₀ R σ +
      cliffE1 x • e₁ R σ + cliffE01 x • e₀₁ R σ :=
  (ofCliffordCoord_toCliffordCoord σ x).symm

/-- Extensionality of elements in `EPHClifford R σ` via their four `R`-coordinates. -/
@[ext]
theorem ephClifford_ext {R : Type*} [CommRing R] {σ : R} {x y : EPHClifford R σ}
    (hre : cliffRe x = cliffRe y) (h0 : cliffE0 x = cliffE0 y)
    (h1 : cliffE1 x = cliffE1 y) (h01 : cliffE01 x = cliffE01 y) : x = y := by
  rw [ephClifford_eq_coords x, ephClifford_eq_coords y, hre, h0, h1, h01]

/-! ### Even Subalgebra Isomorphisms: Complex, Dual, and Double Numbers -/

/-- The generator `e₁ * e₀` of the even subalgebra `Cl⁰(σ)`. -/
def evenUnit (R : Type*) [CommRing R] (σ : R) : CliffordAlgebra.even (ephForm R σ) :=
  (CliffordAlgebra.even.ι (ephForm R σ)).bilin ![0, 1] ![1, 0]

@[simp]
theorem coe_evenUnit (R : Type*) [CommRing R] (σ : R) :
    (evenUnit R σ : EPHClifford R σ) = e₁ R σ * e₀ R σ := by rfl

@[simp]
theorem evenUnit_sq (R : Type*) [CommRing R] (σ : R) :
    evenUnit R σ ^ 2 = algebraMap R (CliffordAlgebra.even (ephForm R σ)) σ := by
  ext1
  rw [Subalgebra.coe_pow, coe_evenUnit, Subalgebra.coe_algebraMap, e₁_mul_e₀_sq]

/-- Bilinear map used to lift pairs of Clifford vectors to an `R`-algebra with `j² = σ`. -/
def evenBilinHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (σ : R) (j : A) (hj : j * j = algebraMap R A σ) :
    CliffordAlgebra.EvenHom (ephForm R σ) A where
  bilin := LinearMap.mk₂ R
    (fun x y => algebraMap R A (-x 0 * y 0 + σ * x 1 * y 1) +
      (x 1 * y 0 - x 0 * y 1) • j)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, Algebra.smul_def]
      have ha : -(x₁ 0 + x₂ 0) * y 0 + σ * (x₁ 1 + x₂ 1) * y 1 =
          (-x₁ 0 * y 0 + σ * x₁ 1 * y 1) + (-x₂ 0 * y 0 + σ * x₂ 1 * y 1) := by ring
      have hb : (x₁ 1 + x₂ 1) * y 0 - (x₁ 0 + x₂ 0) * y 1 =
          (x₁ 1 * y 0 - x₁ 0 * y 1) + (x₂ 1 * y 0 - x₂ 0 * y 1) := by ring
      rw [ha, hb]
      rw [map_add (algebraMap R A) (-x₁ 0 * y 0 + σ * x₁ 1 * y 1),
        map_add (algebraMap R A) (x₁ 1 * y 0 - x₁ 0 * y 1), add_mul]
      abel)
    (fun r x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      have ha : -(r * x 0) * y 0 + σ * (r * x 1) * y 1 =
          r * (-x 0 * y 0 + σ * x 1 * y 1) := by ring
      have hb : r * x 1 * y 0 - r * x 0 * y 1 = r * (x 1 * y 0 - x 0 * y 1) := by ring
      rw [ha, hb, map_mul, map_mul, mul_add, mul_assoc (algebraMap R A r)])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, Algebra.smul_def]
      have ha : -x 0 * (y₁ 0 + y₂ 0) + σ * x 1 * (y₁ 1 + y₂ 1) =
          (-x 0 * y₁ 0 + σ * x 1 * y₁ 1) + (-x 0 * y₂ 0 + σ * x 1 * y₂ 1) := by ring
      have hb : x 1 * (y₁ 0 + y₂ 0) - x 0 * (y₁ 1 + y₂ 1) =
          (x 1 * y₁ 0 - x 0 * y₁ 1) + (x 1 * y₂ 0 - x 0 * y₂ 1) := by ring
      rw [ha, hb]
      rw [map_add (algebraMap R A) (-x 0 * y₁ 0 + σ * x 1 * y₁ 1),
        map_add (algebraMap R A) (x 1 * y₁ 0 - x 0 * y₁ 1), add_mul]
      abel)
    (fun r x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      have ha : -x 0 * (r * y 0) + σ * x 1 * (r * y 1) =
          r * (-x 0 * y 0 + σ * x 1 * y 1) := by ring
      have hb : x 1 * (r * y 0) - x 0 * (r * y 1) = r * (x 1 * y 0 - x 0 * y 1) := by ring
      rw [ha, hb, map_mul, map_mul, mul_add, mul_assoc (algebraMap R A r)])
  contract m := by
    simp only [LinearMap.mk₂_apply, ephForm_apply]
    have h0 : m 1 * m 0 - m 0 * m 1 = 0 := by ring
    rw [h0, zero_smul, add_zero]
    congr 1
    ring
  contract_mid x y z := by
    simp only [LinearMap.mk₂_apply, ephForm_apply, Algebra.smul_def]
    set a₁ := -x 0 * y 0 + σ * x 1 * y 1
    set b₁ := x 1 * y 0 - x 0 * y 1
    set a₂ := -y 0 * z 0 + σ * y 1 * z 1
    set b₂ := y 1 * z 0 - y 0 * z 1
    set q := -(y 0 ^ 2) + σ * y 1 ^ 2
    set a₃ := -x 0 * z 0 + σ * x 1 * z 1
    set b₃ := x 1 * z 0 - x 0 * z 1
    have hcomm : ∀ r : R, algebraMap R A r * j = j * algebraMap R A r :=
      fun r => Algebra.commutes r j
    have hquad1 : a₁ * a₂ + b₁ * b₂ * σ = q * a₃ := by
      simp only [a₁, b₁, a₂, b₂, q, a₃]
      ring
    have hquad2 : a₁ * b₂ + b₁ * a₂ = q * b₃ := by
      simp only [a₁, b₁, a₂, b₂, q, b₃]
      ring
    calc
      (algebraMap R A a₁ + algebraMap R A b₁ * j) *
          (algebraMap R A a₂ + algebraMap R A b₂ * j) =
        algebraMap R A (a₁ * a₂) +
          (algebraMap R A (a₁ * b₂) * j + algebraMap R A (b₁ * a₂) * j) +
          algebraMap R A (b₁ * b₂) * (j * j) := by
            rw [add_mul, mul_add, mul_add, ← mul_assoc (algebraMap R A a₁), ← map_mul,
              mul_assoc (algebraMap R A b₁) j (algebraMap R A a₂), ← hcomm a₂,
              ← mul_assoc (algebraMap R A b₁), ← map_mul,
              mul_assoc (algebraMap R A b₁) j, ← mul_assoc j (algebraMap R A b₂) j,
              ← hcomm b₂, mul_assoc (algebraMap R A b₂) j j,
              ← mul_assoc (algebraMap R A b₁) (algebraMap R A b₂) (j * j), ← map_mul,
              ← map_mul (algebraMap R A) b₁ b₂]
            abel
      _ = algebraMap R A (a₁ * a₂ + b₁ * b₂ * σ) +
          algebraMap R A (a₁ * b₂ + b₁ * a₂) * j := by
            rw [← add_mul, ← map_add, hj, ← map_mul, add_right_comm, ← map_add]
      _ = algebraMap R A (q * a₃) + algebraMap R A (q * b₃) * j := by
            rw [hquad1, hquad2]
      _ = algebraMap R A q * (algebraMap R A a₃ + algebraMap R A b₃ * j) := by
            rw [map_mul (algebraMap R A) q a₃, map_mul (algebraMap R A) q b₃,
              mul_add, mul_assoc (algebraMap R A q)]

private lemma even_bilin_decomp {R : Type*} [CommRing R] (σ : R) (x y : Fin 2 → R) :
    (CliffordAlgebra.even.ι (ephForm R σ)).bilin x y =
      algebraMap R _ (-x 0 * y 0 + σ * x 1 * y 1) +
        (x 1 * y 0 - x 0 * y 1) • evenUnit R σ := by
  ext1
  simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, Algebra.smul_def,
    Subalgebra.coe_mul, coe_evenUnit]
  have hlhs : ((CliffordAlgebra.even.ι (ephForm R σ)).bilin x y : EPHClifford R σ) =
      CliffordAlgebra.ι (ephForm R σ) x * CliffordAlgebra.ι (ephForm R σ) y := by rfl
  rw [hlhs, ι_eq_smul_e₀_add_smul_e₁ σ x, ι_eq_smul_e₀_add_smul_e₁ σ y]
  ext <;> simp

/-- Elliptic case (`σ = -1`): the even subalgebra spanned by `1` and `i = e₁ e₀` is isomorphic as
an `ℝ`-algebra to `ℂ` (Remark 2.1, `parabolic1.tex:1180`). -/
noncomputable def evenEllipticAlgEquiv :
    CliffordAlgebra.even (ephForm ℝ (-1)) ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.even.lift (ephForm ℝ (-1))
      (evenBilinHom (-1) Complex.I (by simp)))
    (Complex.lift ⟨evenUnit ℝ (-1), by
      rw [← sq, evenUnit_sq, map_neg, map_one]⟩)
    (by
      ext1
      change CliffordAlgebra.even.lift (ephForm ℝ (-1))
          (evenBilinHom (-1) Complex.I (by simp))
          (Complex.lift ⟨evenUnit ℝ (-1), by rw [← sq, evenUnit_sq, map_neg, map_one]⟩
            Complex.I) = Complex.I
      have hI : Complex.lift ⟨evenUnit ℝ (-1), by rw [← sq, evenUnit_sq, map_neg, map_one]⟩
          Complex.I = evenUnit ℝ (-1) :=
        Complex.liftAux_apply_I (evenUnit ℝ (-1)) (by rw [← sq, evenUnit_sq, map_neg, map_one])
      rw [hI, evenUnit, CliffordAlgebra.even.lift_ι]
      simp [evenBilinHom])
    (by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext₂
      intro x y
      simp only [CliffordAlgebra.EvenHom.compr₂_bilin, LinearMap.compr₂_apply,
        AlgHom.coe_comp, AlgHom.toLinearMap_apply, Function.comp_apply, AlgHom.id_apply,
        CliffordAlgebra.even.lift_ι]
      dsimp [evenBilinHom]
      have hof : ∀ r : ℝ,
          Complex.lift ⟨evenUnit ℝ (-1), by rw [← sq, evenUnit_sq, map_neg, map_one]⟩
            (r : ℂ) =
          algebraMap ℝ (CliffordAlgebra.even (ephForm ℝ (-1))) r :=
        fun r => AlgHom.commutes _ r
      have hI : Complex.lift ⟨evenUnit ℝ (-1), by rw [← sq, evenUnit_sq, map_neg, map_one]⟩
          Complex.I = evenUnit ℝ (-1) :=
        Complex.liftAux_apply_I (evenUnit ℝ (-1)) (by rw [← sq, evenUnit_sq, map_neg, map_one])
      rw [map_add, map_mul, hof, hof, hI, ← Algebra.smul_def, even_bilin_decomp])

@[simp]
theorem evenEllipticAlgEquiv_evenUnit :
    evenEllipticAlgEquiv (evenUnit ℝ (-1)) = Complex.I := by
  dsimp [evenEllipticAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, evenUnit, CliffordAlgebra.even.lift_ι]
  simp [evenBilinHom]

/-- Parabolic case (`σ = 0`): the even subalgebra spanned by `1` and `ε = e₁ e₀` is isomorphic as
an `R`-algebra to `DualNumber R` (Remark 2.1,
`parabolic1.tex:1180`). -/
def evenParabolicAlgEquiv (R : Type*) [CommRing R] :
    CliffordAlgebra.even (ephForm R 0) ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.even.lift (ephForm R 0)
      (evenBilinHom 0 DualNumber.eps (by simp)))
    (DualNumber.lift ⟨(Algebra.ofId R _, evenUnit R 0),
      by rw [← sq, evenUnit_sq, map_zero],
      fun r => (Algebra.commutes r _).symm⟩)
    (by
      ext
      · simp [evenUnit, evenBilinHom]
      · simp [evenUnit, evenBilinHom])
    (by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext₂
      intro x y
      simp only [CliffordAlgebra.EvenHom.compr₂_bilin, LinearMap.compr₂_apply,
        AlgHom.coe_comp, AlgHom.toLinearMap_apply, Function.comp_apply, AlgHom.id_apply,
        CliffordAlgebra.even.lift_ι]
      dsimp [evenBilinHom]
      have hcomm : (DualNumber.lift ⟨(Algebra.ofId R _, evenUnit R 0),
          by rw [← sq, evenUnit_sq, map_zero], fun r => (Algebra.commutes r _).symm⟩)
          ((algebraMap R (DualNumber R)) (-x 0 * y 0 + 0 * x 1 * y 1)) =
          algebraMap R (CliffordAlgebra.even (ephForm R 0)) (-x 0 * y 0 + 0 * x 1 * y 1) :=
        AlgHom.commutes _ _
      rw [map_add, hcomm, map_smul, DualNumber.lift_apply_eps, even_bilin_decomp])

@[simp]
theorem evenParabolicAlgEquiv_evenUnit (R : Type*) [CommRing R] :
    evenParabolicAlgEquiv R (evenUnit R 0) = DualNumber.eps := by
  dsimp [evenParabolicAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, evenUnit, CliffordAlgebra.even.lift_ι]
  simp [evenBilinHom]

/-- Hyperbolic case (`σ = 1`): over any commutative ring `R`, the even subalgebra spanned by `1`
and `e = e₁ e₀` (`e² = 1`, double numbers) is isomorphic as an `R`-algebra to `SplitComplex R`
(Remark 2.1, `parabolic1.tex:1180`). -/
def evenHyperbolicAlgEquiv (R : Type*) [CommRing R] :
    CliffordAlgebra.even (ephForm R 1) ≃ₐ[R] SplitComplex R :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.even.lift (ephForm R 1)
      (evenBilinHom 1 (QuadraticAlgebra.omega : SplitComplex R)
        (by rw [← sq, SplitComplex.omega_sq, map_one])))
    { toFun := fun z => algebraMap R _ z.re + z.im • evenUnit R 1
      map_one' := by
        change algebraMap R _ (1 : SplitComplex R).re + (1 : SplitComplex R).im • evenUnit R 1 = 1
        simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun z w => by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero,
          Algebra.smul_def]
        have hcomm : ∀ r : R,
            algebraMap R (CliffordAlgebra.even (ephForm R 1)) r * evenUnit R 1 =
              evenUnit R 1 * algebraMap R (CliffordAlgebra.even (ephForm R 1)) r :=
          fun r => Algebra.commutes r _
        have hsq : evenUnit R 1 * evenUnit R 1 = 1 := by
          rw [← sq, evenUnit_sq, map_one]
        calc
          algebraMap R _ (z.re * w.re + z.im * w.im) +
              algebraMap R _ (z.re * w.im + z.im * w.re) * evenUnit R 1 =
            (algebraMap R _ (z.re * w.re) + algebraMap R _ (z.im * w.im)) +
              (algebraMap R _ (z.re * w.im) * evenUnit R 1 +
                algebraMap R _ (z.im * w.re) * evenUnit R 1) := by
            simp only [map_add, add_mul]
          _ = algebraMap R _ z.re * algebraMap R _ w.re +
                algebraMap R _ z.re * (algebraMap R _ w.im * evenUnit R 1) +
                (algebraMap R _ z.im * evenUnit R 1 * algebraMap R _ w.re +
                  algebraMap R _ z.im * evenUnit R 1 *
                    (algebraMap R _ w.im * evenUnit R 1)) := by
            simp only [map_mul, mul_assoc]
            rw [← hcomm w.re, ← mul_assoc (evenUnit R 1) (algebraMap R _ w.im),
              ← hcomm w.im, mul_assoc (algebraMap R _ w.im) (evenUnit R 1) (evenUnit R 1), hsq,
              mul_one]
            abel
          _ = (algebraMap R _ z.re + algebraMap R _ z.im * evenUnit R 1) *
                (algebraMap R _ w.re + algebraMap R _ w.im * evenUnit R 1) := by
            rw [add_mul, mul_add, mul_add]
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_smul]
        abel
      commutes' := fun r => by simp }
    (by
      refine AlgHom.ext fun z => ?_
      simp only [AlgHom.coe_comp, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Function.comp_apply, AlgHom.id_apply, map_add, AlgHom.commutes,
        map_smul, evenUnit, CliffordAlgebra.even.lift_ι]
      dsimp [evenBilinHom]
      ext <;> simp)
    (by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext₂
      intro x y
      simp only [CliffordAlgebra.EvenHom.compr₂_bilin, LinearMap.compr₂_apply,
        AlgHom.coe_comp, AlgHom.toLinearMap_apply, Function.comp_apply, AlgHom.id_apply,
        CliffordAlgebra.even.lift_ι, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      dsimp [evenBilinHom]
      rw [even_bilin_decomp]
      simp)

@[simp]
theorem evenHyperbolicAlgEquiv_evenUnit (R : Type*) [CommRing R] :
    evenHyperbolicAlgEquiv R (evenUnit R 1) = QuadraticAlgebra.omega := by
  dsimp [evenHyperbolicAlgEquiv]
  rw [AlgEquiv.ofAlgHom_apply, evenUnit, CliffordAlgebra.even.lift_ι]
  simp [evenBilinHom]

/-- Null-coordinate form of the hyperbolic even subalgebra isomorphism (`σ = 1` with `2`
invertible): `Cl⁰(1) ≃ₐ[R] R × R` sending `u + e v` (`e = e₁ e₀`) to `(u - v, u + v)` and
`e` to `(-1, 1)`. -/
def evenHyperbolicNullAlgEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    CliffordAlgebra.even (ephForm R 1) ≃ₐ[R] R × R :=
  (evenHyperbolicAlgEquiv R).trans SplitComplex.toNullCoordsAlgEquiv

@[simp]
theorem evenHyperbolicNullAlgEquiv_evenUnit (R : Type*) [CommRing R] [Invertible (2 : R)] :
    evenHyperbolicNullAlgEquiv R (evenUnit R 1) = (-1, 1) := by
  rw [evenHyperbolicNullAlgEquiv, AlgEquiv.trans_apply, evenHyperbolicAlgEquiv_evenUnit,
    SplitComplex.toNullCoordsAlgEquiv_apply]
  ext <;> simp

end CliffordAlgebra

/-! ### 2. Clifford Conjugation, Norm, Inverses, and the Vector Plane `ℝ^σ` -/

section ConjugationAndPlane

/-- Clifford conjugation `x ↦ x̄` (`involute ∘ reverse`), negating `e₀`, `e₁`, and `e₀₁`. -/
def cliffConj {R : Type*} [CommRing R] {σ : R} : EPHClifford R σ →ₗ[R] EPHClifford R σ :=
  CliffordAlgebra.involute.toLinearMap.comp CliffordAlgebra.reverse

@[simp]
theorem cliffConj_one {R : Type*} [CommRing R] {σ : R} :
    cliffConj (1 : EPHClifford R σ) = 1 := by simp [cliffConj]

@[simp]
theorem cliffConj_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffConj (algebraMap R (EPHClifford R σ) r) = algebraMap R (EPHClifford R σ) r := by
  simp [cliffConj]

@[simp]
theorem cliffConj_e₀ {R : Type*} [CommRing R] {σ : R} :
    cliffConj (e₀ R σ) = -e₀ R σ := by simp [cliffConj, e₀]

@[simp]
theorem cliffConj_e₁ {R : Type*} [CommRing R] {σ : R} :
    cliffConj (e₁ R σ) = -e₁ R σ := by simp [cliffConj, e₁]

@[simp]
theorem cliffConj_e₀₁ {R : Type*} [CommRing R] {σ : R} :
    cliffConj (e₀₁ R σ) = -e₀₁ R σ := by
  rw [cliffConj, LinearMap.comp_apply, e₀₁, CliffordAlgebra.reverse.map_mul,
    e₁_def, e₀_def, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]
  change CliffordAlgebra.involute
      (CliffordAlgebra.ι (ephForm R σ) ![0, 1] * CliffordAlgebra.ι (ephForm R σ) ![1, 0]) =
    -e₀₁ R σ
  rw [map_mul, CliffordAlgebra.involute_ι, CliffordAlgebra.involute_ι, ← e₁_def, ← e₀_def,
    neg_mul_neg, e₁_mul_e₀_eq_neg_e₀₁]

theorem cliffConj_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffConj (x * y) = cliffConj y * cliffConj x := by
  rw [cliffConj, LinearMap.comp_apply, CliffordAlgebra.reverse.map_mul,
    AlgHom.coe_toLinearMap, map_mul]
  rfl

@[simp]
theorem cliffConj_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffConj (cliffConj x) = x := by
  have hx := ephClifford_eq_coords x
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, cliffConj_algebraMap, cliffConj_e₀, cliffConj_e₁, cliffConj_e₀₁,
    smul_neg, map_neg, neg_neg]
  exact hx.symm

@[simp]
theorem cliffRe_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffRe (cliffConj x) = cliffRe x := by
  conv_lhs => rw [ephClifford_eq_coords x]
  simp

@[simp]
theorem cliffE0_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffE0 (cliffConj x) = -cliffE0 x := by
  conv_lhs => rw [ephClifford_eq_coords x]
  simp

@[simp]
theorem cliffE1_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffE1 (cliffConj x) = -cliffE1 x := by
  conv_lhs => rw [ephClifford_eq_coords x]
  simp

@[simp]
theorem cliffE01_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffE01 (cliffConj x) = -cliffE01 x := by
  conv_lhs => rw [ephClifford_eq_coords x]
  simp

/-- Scalar Clifford norm-squared `x * x̄ = a² + b² - σ c² - σ d²`. -/
def cliffNormSq {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) : R :=
  cliffRe x ^ 2 + cliffE0 x ^ 2 - σ * cliffE1 x ^ 2 - σ * cliffE01 x ^ 2

theorem cliffNormSq_def {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffNormSq x = cliffRe x ^ 2 + cliffE0 x ^ 2 - σ * cliffE1 x ^ 2 - σ * cliffE01 x ^ 2 := by rfl

@[simp] theorem cliffNormSq_one {R : Type*} [CommRing R] {σ : R} :
    cliffNormSq (1 : EPHClifford R σ) = 1 := by simp [cliffNormSq]
@[simp] theorem cliffNormSq_zero {R : Type*} [CommRing R] {σ : R} :
    cliffNormSq (0 : EPHClifford R σ) = 0 := by simp [cliffNormSq]
@[simp] theorem cliffNormSq_algebraMap {R : Type*} [CommRing R] {σ : R} (r : R) :
    cliffNormSq (algebraMap R (EPHClifford R σ) r) = r ^ 2 := by simp [cliffNormSq]
@[simp] theorem cliffNormSq_smul {R : Type*} [CommRing R] {σ : R} (r : R)
    (x : EPHClifford R σ) : cliffNormSq (r • x) = r ^ 2 * cliffNormSq x := by
  simp only [cliffNormSq, map_smul, smul_eq_mul]
  ring
@[simp] theorem cliffNormSq_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffNormSq (cliffConj x) = cliffNormSq x := by simp [cliffNormSq]

theorem mul_cliffConj {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    x * cliffConj x = algebraMap R (EPHClifford R σ) (cliffNormSq x) := by
  ext <;> simp [cliffNormSq] <;> ring

theorem cliffConj_mul_self {R : Type*} [CommRing R] {σ : R} (x : EPHClifford R σ) :
    cliffConj x * x = algebraMap R (EPHClifford R σ) (cliffNormSq x) := by
  ext <;> simp [cliffNormSq] <;> ring

theorem cliffNormSq_mul {R : Type*} [CommRing R] {σ : R} (x y : EPHClifford R σ) :
    cliffNormSq (x * y) = cliffNormSq x * cliffNormSq y := by
  simp only [cliffNormSq, cliffRe_mul, cliffE0_mul, cliffE1_mul, cliffE01_mul]
  ring

/-- Clifford inverse `x⁻¹ = (cliffNormSq x)⁻¹ • cliffConj x` over a field `K`. -/
def cliffInv {K : Type*} [Field K] {σ : K} (x : EPHClifford K σ) : EPHClifford K σ :=
  (cliffNormSq x)⁻¹ • cliffConj x

theorem cliffInv_def {K : Type*} [Field K] {σ : K} (x : EPHClifford K σ) :
    cliffInv x = (cliffNormSq x)⁻¹ • cliffConj x := by rfl

@[simp] theorem cliffInv_one {K : Type*} [Field K] {σ : K} :
    cliffInv (1 : EPHClifford K σ) = 1 := by simp [cliffInv]

theorem mul_cliffInv {K : Type*} [Field K] {σ : K} {x : EPHClifford K σ}
    (hx : cliffNormSq x ≠ 0) : x * cliffInv x = 1 := by
  rw [cliffInv, mul_smul_comm, mul_cliffConj, Algebra.algebraMap_eq_smul_one, smul_smul,
    inv_mul_cancel₀ hx, one_smul]

theorem cliffInv_mul {K : Type*} [Field K] {σ : K} {x : EPHClifford K σ}
    (hx : cliffNormSq x ≠ 0) : cliffInv x * x = 1 := by
  rw [cliffInv, smul_mul_assoc, cliffConj_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul,
    inv_mul_cancel₀ hx, one_smul]

theorem cliffInv_mul_distrib {K : Type*} [Field K] {σ : K} (x y : EPHClifford K σ) :
    cliffInv (x * y) = cliffInv y * cliffInv x := by
  rw [cliffInv, cliffInv, cliffInv, cliffNormSq_mul, mul_inv, mul_comm (cliffNormSq x)⁻¹,
    cliffConj_mul, smul_mul_smul_comm]

/-- Non-commutative right Clifford quotient `a / b := a * b⁻¹`. -/
def cliffDiv {K : Type*} [Field K] {σ : K} (x y : EPHClifford K σ) : EPHClifford K σ :=
  x * cliffInv y

theorem cliffDiv_def {K : Type*} [Field K] {σ : K} (x y : EPHClifford K σ) :
    cliffDiv x y = x * cliffInv y := by rfl

/-- Right cancellation `(a * c) / (b * c) = a / b` for non-null `c`. -/
theorem cliffDiv_mul_right {K : Type*} [Field K] {σ : K} (a b : EPHClifford K σ)
    {c : EPHClifford K σ} (hc : cliffNormSq c ≠ 0) :
    cliffDiv (a * c) (b * c) = cliffDiv a b := by
  rw [cliffDiv, cliffInv_mul_distrib, ← mul_assoc, mul_assoc a c, mul_cliffInv hc, mul_one,
    cliffDiv]

/-- Explicit witness that left factors do not cancel in `cliffDiv`. -/
theorem exists_cliffDiv_mul_left_ne :
    ∃ (c a b : EPHClifford ℝ (-1)), cliffNormSq c ≠ 0 ∧ cliffNormSq b ≠ 0 ∧
      cliffDiv (c * a) (c * b) ≠ cliffDiv a b := by
  refine ⟨e₀ ℝ (-1), e₁ ℝ (-1), 1, ?_, ?_, ?_⟩
  · simp [cliffNormSq]
  · simp [cliffNormSq]
  · intro h
    have h1 := congrArg cliffE1 h
    simp [cliffDiv, cliffInv, cliffNormSq] at h1
    linarith

/-- Embedding of the plane `R × R` as vectors `u e₀ + v e₁` in `EPHClifford R σ`. -/
def planeVec (R : Type*) [CommRing R] (σ : R) (p : R × R) : EPHClifford R σ :=
  p.1 • e₀ R σ + p.2 • e₁ R σ

theorem planeVec_def (R : Type*) [CommRing R] (σ : R) (p : R × R) :
    planeVec R σ p = p.1 • e₀ R σ + p.2 • e₁ R σ := by rfl

@[simp] theorem cliffRe_planeVec {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cliffRe (planeVec R σ p) = 0 := by simp [planeVec]
@[simp] theorem cliffE0_planeVec {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cliffE0 (planeVec R σ p) = p.1 := by simp [planeVec]
@[simp] theorem cliffE1_planeVec {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cliffE1 (planeVec R σ p) = p.2 := by simp [planeVec]
@[simp] theorem cliffE01_planeVec {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cliffE01 (planeVec R σ p) = 0 := by simp [planeVec]

@[simp] theorem planeVec_zero (R : Type*) [CommRing R] (σ : R) :
    planeVec R σ (0, 0) = 0 := by simp [planeVec]

theorem planeVec_injective (R : Type*) [CommRing R] (σ : R) :
    Function.Injective (planeVec R σ) := by
  intro p q h
  ext
  · simpa using congrArg cliffE0 h
  · simpa using congrArg cliffE1 h

@[simp]
theorem planeVec_mul_self {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    planeVec R σ p * planeVec R σ p =
      algebraMap R (EPHClifford R σ) (-(p.1 ^ 2 - σ * p.2 ^ 2)) := by
  ext <;> simp <;> ring

@[simp]
theorem planeVec_sq {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    planeVec R σ p ^ 2 = algebraMap R (EPHClifford R σ) (-(p.1 ^ 2 - σ * p.2 ^ 2)) := by
  rw [sq, planeVec_mul_self]

@[simp]
theorem cliffNormSq_planeVec {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    cliffNormSq (planeVec R σ p) = p.1 ^ 2 - σ * p.2 ^ 2 := by
  simp only [cliffNormSq, cliffRe_planeVec, cliffE0_planeVec, cliffE1_planeVec,
    cliffE01_planeVec]
  ring

/-- Elliptic complexification `u e₀ + v e₁ = e₀ * (u + v * (e₁ e₀))`
(Eq. (2.2), `parabolic1.tex:1164`). -/
theorem planeVec_eq_e₀_mul_even {R : Type*} [CommRing R] (σ : R) (p : R × R) :
    planeVec R σ p = e₀ R σ *
      (algebraMap R (EPHClifford R σ) p.1 + p.2 • (e₁ R σ * e₀ R σ)) := by
  ext <;> simp

end ConjugationAndPlane

end Papers.arxiv_math_0512416
