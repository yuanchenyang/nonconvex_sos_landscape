import TernarySextic.TernarySexticProof.FlatLefschetz
import TernarySextic.TernarySexticProof.ProductSpaces
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Bilinear

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- The degree-four piece of the apolar quotient. -/
abbrev ApolarPieceFour (lambda : ApolarFunctional) :=
  Form 4 ⧸ leftApolarKernel lambda 4 2

def apolarPieceFourMk (lambda : ApolarFunctional) :
    Form 4 →ₗ[ℝ] ApolarPieceFour lambda :=
  Submodule.mkQ _

/-- Multiplication by an arbitrary linear form from degree two to degree
three in the apolar quotient. -/
def apolarMul23 (lambda : ApolarFunctional) (x : Form 1) :
    ApolarPieceTwo lambda →ₗ[ℝ] ApolarPieceThree lambda :=
  Submodule.mapQ
    (leftApolarKernel lambda 2 4)
    (leftApolarKernel lambda 3 3)
    (formMulRight x)
    (by
      intro f hf
      exact formMul_mem_leftApolarKernel f x hf)

@[simp] theorem apolarMul23_mk
    (lambda : ApolarFunctional) (x : Form 1) (f : Form 2) :
    apolarMul23 lambda x (apolarPieceTwoMk lambda f) =
      apolarPieceThreeMk lambda (formMul f x) := rfl

/-- Multiplication by a linear form from degree three to degree four. -/
def apolarMul34 (lambda : ApolarFunctional) (x : Form 1) :
    ApolarPieceThree lambda →ₗ[ℝ] ApolarPieceFour lambda :=
  Submodule.mapQ
    (leftApolarKernel lambda 3 3)
    (leftApolarKernel lambda 4 2)
    (formMulRight x)
    (by
      intro f hf
      exact formMul_mem_leftApolarKernel f x hf)

@[simp] theorem apolarMul34_mk
    (lambda : ApolarFunctional) (x : Form 1) (f : Form 3) :
    apolarMul34 lambda x (apolarPieceThreeMk lambda f) =
      apolarPieceFourMk lambda (formMul f x) := rfl

theorem apolarMul23_eq_flatLefschetzMap
    (lambda : ApolarFunctional) (ell : Form 1) :
    apolarMul23 lambda ell = flatLefschetzMap lambda ell := rfl

/-- Multiplication by the flat Lefschetz form remains injective one degree
past the plateau.  This is the elementary Gorenstein-duality step used to
prove that the dehomogenized multiplication operators commute. -/
theorem apolarMul34_injective_of_flat
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Injective (apolarMul34 lambda ell) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm
  · intro g hg
    revert hg
    refine Submodule.Quotient.induction_on
      (leftApolarKernel lambda 3 3) g ?_
    intro f hf
    rw [LinearMap.mem_ker] at hf
    change Submodule.Quotient.mk f = 0
    change apolarPieceFourMk lambda (formMul f ell) = 0 at hf
    change (Submodule.Quotient.mk (formMul f ell) :
      Form 4 ⧸ leftApolarKernel lambda 4 2) = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero] at hf
    rw [Submodule.Quotient.mk_eq_zero]
    rw [mem_leftApolarKernel]
    intro q
    obtain ⟨a, ha⟩ := hflat.2 (apolarPieceThreeMk lambda q)
    refine Submodule.Quotient.induction_on
      (leftApolarKernel lambda 2 4) a ?_ ha
    intro b hb
    change apolarPieceThreeMk lambda (formMul b ell) =
      apolarPieceThreeMk lambda q at hb
    have hq : apolarPieceThreeMk lambda q =
        apolarPieceThreeMk lambda (formMul b ell) := hb.symm
    have hdiff : q - formMul b ell ∈ leftApolarKernel lambda 3 3 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa using congrArg (fun z ↦ z - apolarPieceThreeMk lambda
        (formMul b ell)) hq
    have hpairDiff := (mem_leftApolarKernel.mp hdiff) f
    have hpairFlat := (mem_leftApolarKernel.mp hf) b
    have heq : lambda (q.1 * f.1) =
        lambda ((formMul b ell).1 * f.1) := by
      apply sub_eq_zero.mp
      simpa [Submodule.coe_sub, sub_mul, map_sub] using hpairDiff
    calc
      lambda (f.1 * q.1) = lambda (q.1 * f.1) := by rw [mul_comm]
      _ = lambda ((formMul b ell).1 * f.1) := heq
      _ = 0 := by
        simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hpairFlat
  · exact bot_le

/-- The linear equivalence supplied by a flat Lefschetz form. -/
def flatLefschetzEquiv
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    ApolarPieceTwo lambda ≃ₗ[ℝ] ApolarPieceThree lambda :=
  LinearEquiv.ofBijective (flatLefschetzMap lambda ell) hflat

/-- Dehomogenized multiplication by `x`, acting on the degree-two apolar
piece: multiply into degree three and divide by the flat form `ell`. -/
def flatMultiplicationOperator
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1) :
    Module.End ℝ (ApolarPieceTwo lambda) :=
  (flatLefschetzEquiv hflat).symm.toLinearMap.comp (apolarMul23 lambda x)

@[simp] theorem flatLefschetzMap_flatMultiplicationOperator
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1)
    (a : ApolarPieceTwo lambda) :
    flatLefschetzMap lambda ell (flatMultiplicationOperator hflat x a) =
      apolarMul23 lambda x a := by
  simp [flatMultiplicationOperator, flatLefschetzEquiv]

theorem apolarMul23_add
    (lambda : ApolarFunctional) (x y : Form 1)
    (a : ApolarPieceTwo lambda) :
    apolarMul23 lambda (x + y) a =
      apolarMul23 lambda x a + apolarMul23 lambda y a := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro f
  change apolarPieceThreeMk lambda (formMul f (x + y)) =
    apolarPieceThreeMk lambda (formMul f x) +
      apolarPieceThreeMk lambda (formMul f y)
  rw [formMul_add_right, map_add]

theorem apolarMul23_smul
    (lambda : ApolarFunctional) (c : ℝ) (x : Form 1)
    (a : ApolarPieceTwo lambda) :
    apolarMul23 lambda (c • x) a = c • apolarMul23 lambda x a := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro f
  change apolarPieceThreeMk lambda (formMul f (c • x)) =
    c • apolarPieceThreeMk lambda (formMul f x)
  rw [formMul_smul_right, map_smul]

theorem flatMultiplicationOperator_add
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x y : Form 1) :
    flatMultiplicationOperator hflat (x + y) =
      flatMultiplicationOperator hflat x +
        flatMultiplicationOperator hflat y := by
  apply LinearMap.ext
  intro a
  apply hflat.1
  simp only [LinearMap.add_apply, map_add]
  rw [flatLefschetzMap_flatMultiplicationOperator,
    flatLefschetzMap_flatMultiplicationOperator,
    flatLefschetzMap_flatMultiplicationOperator]
  exact apolarMul23_add lambda x y a

theorem flatMultiplicationOperator_smul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (c : ℝ) (x : Form 1) :
    flatMultiplicationOperator hflat (c • x) =
      c • flatMultiplicationOperator hflat x := by
  apply LinearMap.ext
  intro a
  apply hflat.1
  simp only [LinearMap.smul_apply, map_smul]
  rw [flatLefschetzMap_flatMultiplicationOperator,
    flatLefschetzMap_flatMultiplicationOperator]
  exact apolarMul23_smul lambda c x a

@[simp] theorem flatMultiplicationOperator_ell
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatMultiplicationOperator hflat ell = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply hflat.1
  rw [flatLefschetzMap_flatMultiplicationOperator,
    apolarMul23_eq_flatLefschetzMap]
  simp

theorem apolarMul34_apolarMul23_comm
    (lambda : ApolarFunctional) (x y : Form 1)
    (a : ApolarPieceTwo lambda) :
    apolarMul34 lambda x (apolarMul23 lambda y a) =
      apolarMul34 lambda y (apolarMul23 lambda x a) := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro f
  apply (Submodule.Quotient.eq (leftApolarKernel lambda 4 2)).2
  have heq : formMul (formMul f y) x = formMul (formMul f x) y := by
    apply Subtype.ext
    simp [formMul, mul_comm, mul_left_comm]
  change formMul (formMul f y) x - formMul (formMul f x) y ∈
    leftApolarKernel lambda 4 2
  rw [heq, sub_self]
  exact Submodule.zero_mem _

/-- The dehomogenized multiplication operators commute pairwise. -/
theorem flatMultiplicationOperator_comm
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x y : Form 1) :
    flatMultiplicationOperator hflat x * flatMultiplicationOperator hflat y =
      flatMultiplicationOperator hflat y * flatMultiplicationOperator hflat x := by
  apply LinearMap.ext
  intro a
  apply hflat.1
  apply apolarMul34_injective_of_flat hflat
  change apolarMul34 lambda ell
      (flatLefschetzMap lambda ell
        (flatMultiplicationOperator hflat x
          (flatMultiplicationOperator hflat y a))) =
    apolarMul34 lambda ell
      (flatLefschetzMap lambda ell
        (flatMultiplicationOperator hflat y
          (flatMultiplicationOperator hflat x a)))
  rw [flatLefschetzMap_flatMultiplicationOperator,
    flatLefschetzMap_flatMultiplicationOperator]
  have hy : apolarMul23 lambda ell
      (flatMultiplicationOperator hflat y a) = apolarMul23 lambda y a := by
    change flatLefschetzMap lambda ell
      (flatMultiplicationOperator hflat y a) = apolarMul23 lambda y a
    exact flatLefschetzMap_flatMultiplicationOperator hflat y a
  have hx : apolarMul23 lambda ell
      (flatMultiplicationOperator hflat x a) = apolarMul23 lambda x a := by
    change flatLefschetzMap lambda ell
      (flatMultiplicationOperator hflat x a) = apolarMul23 lambda x a
    exact flatLefschetzMap_flatMultiplicationOperator hflat x a
  calc
    apolarMul34 lambda ell
        (apolarMul23 lambda x (flatMultiplicationOperator hflat y a)) =
        apolarMul34 lambda x
          (apolarMul23 lambda ell (flatMultiplicationOperator hflat y a)) :=
      apolarMul34_apolarMul23_comm lambda ell x
        (flatMultiplicationOperator hflat y a)
    _ = apolarMul34 lambda x (apolarMul23 lambda y a) := by rw [hy]
    _ = apolarMul34 lambda y (apolarMul23 lambda x a) :=
      apolarMul34_apolarMul23_comm lambda x y a
    _ = apolarMul34 lambda y
        (apolarMul23 lambda ell (flatMultiplicationOperator hflat x a)) := by
      rw [hx]
    _ = apolarMul34 lambda ell
        (apolarMul23 lambda y (flatMultiplicationOperator hflat x a)) :=
      (apolarMul34_apolarMul23_comm lambda ell y
        (flatMultiplicationOperator hflat x a)).symm

/-- The finite commutative operator algebra generated by dehomogenized
linear multiplication. -/
def FlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :=
  Algebra.adjoin ℝ
    (Set.range (flatMultiplicationOperator hflat) :
      Set (Module.End ℝ (ApolarPieceTwo lambda)))

@[instance_reducible] instance instCommRingFlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    CommRing (FlatOperatorAlgebra hflat) :=
  Algebra.adjoinCommRingOfComm ℝ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact flatMultiplicationOperator_comm hflat x y)

@[instance_reducible] instance instModuleFlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Module ℝ (FlatOperatorAlgebra hflat) :=
  SMulMemClass.toModule (Algebra.adjoin ℝ
    (Set.range (flatMultiplicationOperator hflat) :
      Set (Module.End ℝ (ApolarPieceTwo lambda))))

@[instance_reducible] instance instAlgebraFlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Algebra ℝ (FlatOperatorAlgebra hflat) :=
  SubalgebraClass.toAlgebra (Algebra.adjoin ℝ
    (Set.range (flatMultiplicationOperator hflat) :
      Set (Module.End ℝ (ApolarPieceTwo lambda))))

/-- The class of `ell²`, which is a cyclic vector for the flat operator
algebra. -/
def flatBaseVector
    {lambda : ApolarFunctional} (ell : Form 1) :
    ApolarPieceTwo lambda :=
  apolarPieceTwoMk lambda (formMul ell ell)

/-- A linear multiplication operator, regarded as an element of the
generated operator algebra. -/
def flatOperatorGenerator
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1) :
    FlatOperatorAlgebra hflat :=
  ⟨flatMultiplicationOperator hflat x,
    Algebra.subset_adjoin ⟨x, rfl⟩⟩

/-- Degree-one forms act as the generating elements of the flat operator
algebra. -/
def flatRhoOne
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Form 1 →ₗ[ℝ] FlatOperatorAlgebra hflat where
  toFun := flatOperatorGenerator hflat
  map_add' := by
    intro x y
    apply Subtype.ext
    exact flatMultiplicationOperator_add hflat x y
  map_smul' := by
    intro c x
    apply Subtype.ext
    exact flatMultiplicationOperator_smul hflat c x

@[simp] theorem flatRhoOne_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1) :
    flatRhoOne hflat x = flatOperatorGenerator hflat x := rfl

@[simp] theorem flatRhoOne_ell
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatRhoOne hflat ell = 1 := by
  apply Subtype.ext
  exact flatMultiplicationOperator_ell hflat

/-- Evaluation of a flat operator at the cyclic vector `ell²`. -/
def flatOperatorEvaluation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    FlatOperatorAlgebra hflat →ₗ[ℝ] ApolarPieceTwo lambda where
  toFun r := r.1 (flatBaseVector ell)
  map_add' := by
    intro r s
    exact LinearMap.add_apply r.1 s.1 (flatBaseVector ell)
  map_smul' := by
    intro c r
    exact LinearMap.smul_apply c r.1 (flatBaseVector ell)

@[simp] theorem flatOperatorEvaluation_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (r : FlatOperatorAlgebra hflat) :
    flatOperatorEvaluation hflat r = r.1 (flatBaseVector ell) := rfl

private theorem flatMultiplicationOperator_base
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1) :
    flatMultiplicationOperator hflat x (flatBaseVector ell) =
      apolarPieceTwoMk lambda (formMul ell x) := by
  apply hflat.1
  rw [flatLefschetzMap_flatMultiplicationOperator]
  change apolarPieceThreeMk lambda (formMul (formMul ell ell) x) =
    apolarPieceThreeMk lambda (formMul (formMul ell x) ell)
  congr 1
  apply Subtype.ext
  simp [formMul, mul_comm, mul_left_comm]

private theorem flatMultiplicationOperator_linear_product
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x y : Form 1) :
    flatMultiplicationOperator hflat x
        (apolarPieceTwoMk lambda (formMul ell y)) =
      apolarPieceTwoMk lambda (formMul x y) := by
  apply hflat.1
  rw [flatLefschetzMap_flatMultiplicationOperator]
  change apolarPieceThreeMk lambda (formMul (formMul ell y) x) =
    apolarPieceThreeMk lambda (formMul (formMul x y) ell)
  congr 1
  apply Subtype.ext
  simp [formMul, mul_comm, mul_left_comm]

@[simp] theorem flatOperatorEvaluation_generator_mul_generator
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x y : Form 1) :
    flatOperatorEvaluation hflat
        (flatOperatorGenerator hflat x * flatOperatorGenerator hflat y) =
      apolarPieceTwoMk lambda (formMul x y) := by
  change flatMultiplicationOperator hflat x
      (flatMultiplicationOperator hflat y (flatBaseVector ell)) = _
  rw [flatMultiplicationOperator_base,
    flatMultiplicationOperator_linear_product]

/-- Products of the linear generators show that the cyclic evaluation map
is onto the entire degree-two apolar quotient. -/
theorem flatOperatorEvaluation_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatOperatorEvaluation hflat) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  intro a _ha
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro f
  have hf : f ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 1)) := by
    rw [submoduleProduct_top_linears_eq_top]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨xy, rfl⟩ := hz
      refine ⟨flatOperatorGenerator hflat xy.1 *
        flatOperatorGenerator hflat xy.2, ?_⟩
      exact flatOperatorEvaluation_generator_mul_generator hflat xy.1 xy.2
  | zero =>
      exact (flatOperatorEvaluation hflat).range.zero_mem
  | add f g _hf _hg hfm hgm =>
      simpa using (Submodule.add_mem (flatOperatorEvaluation hflat).range hfm hgm)
  | smul c f _hf hfm =>
      simpa using (Submodule.smul_mem (flatOperatorEvaluation hflat).range c hfm)

/-- Cyclicity plus commutativity makes evaluation faithful. -/
theorem flatOperatorEvaluation_injective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Injective (flatOperatorEvaluation hflat) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm
  · intro r hr
    change r = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    obtain ⟨s, rfl⟩ := flatOperatorEvaluation_surjective hflat a
    have hrs : r * s = s * r := mul_comm r s
    change r.1 (s.1 (flatBaseVector ell)) = 0
    calc
      r.1 (s.1 (flatBaseVector ell)) =
          (r * s).1 (flatBaseVector ell) := rfl
      _ = (s * r).1 (flatBaseVector ell) := by rw [hrs]
      _ = s.1 (r.1 (flatBaseVector ell)) := rfl
      _ = 0 := by
        rw [LinearMap.mem_ker] at hr
        change r.1 (flatBaseVector ell) = 0 at hr
        rw [hr, map_zero]
  · exact bot_le

/-- The operator algebra is linearly identical to the degree-two apolar
piece by cyclic evaluation. -/
def flatOperatorEvaluationEquiv
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    FlatOperatorAlgebra hflat ≃ₗ[ℝ] ApolarPieceTwo lambda :=
  LinearEquiv.ofBijective (flatOperatorEvaluation hflat)
    ⟨flatOperatorEvaluation_injective hflat,
      flatOperatorEvaluation_surjective hflat⟩

/-- The degree-two quotient map into the flat operator algebra. -/
def flatRhoTwo
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Form 2 →ₗ[ℝ] FlatOperatorAlgebra hflat :=
  (flatOperatorEvaluationEquiv hflat).symm.toLinearMap.comp
    (apolarPieceTwoMk lambda)

@[simp] theorem flatOperatorEvaluation_flatRhoTwo
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (q : Form 2) :
    flatOperatorEvaluation hflat (flatRhoTwo hflat q) =
      apolarPieceTwoMk lambda q := by
  change flatOperatorEvaluation hflat
      ((flatOperatorEvaluationEquiv hflat).symm
        (apolarPieceTwoMk lambda q)) = _
  exact (flatOperatorEvaluationEquiv hflat).apply_symm_apply _

@[simp] theorem flatRhoTwo_formMul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x y : Form 1) :
    flatRhoTwo hflat (formMul x y) =
      flatRhoOne hflat x * flatRhoOne hflat y := by
  apply (flatOperatorEvaluationEquiv hflat).injective
  change flatOperatorEvaluation hflat (flatRhoTwo hflat (formMul x y)) =
    flatOperatorEvaluation hflat
      (flatOperatorGenerator hflat x * flatOperatorGenerator hflat y)
  rw [flatOperatorEvaluation_flatRhoTwo,
    flatOperatorEvaluation_generator_mul_generator]

theorem flatRhoTwo_eq_zero_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (q : Form 2) :
    flatRhoTwo hflat q = 0 ↔ q ∈ leftApolarKernel lambda 2 4 := by
  constructor
  · intro hq
    have heval := congrArg (flatOperatorEvaluation hflat) hq
    rw [flatOperatorEvaluation_flatRhoTwo, map_zero] at heval
    exact (Submodule.Quotient.mk_eq_zero _).mp heval
  · intro hq
    have hmk : apolarPieceTwoMk lambda q = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hq
    apply (flatOperatorEvaluationEquiv hflat).injective
    change flatOperatorEvaluation hflat (flatRhoTwo hflat q) =
      flatOperatorEvaluation hflat 0
    rw [flatOperatorEvaluation_flatRhoTwo, hmk, map_zero]

instance instModuleFiniteFlatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
  Module.Finite.of_injective (flatOperatorEvaluation hflat)
    (flatOperatorEvaluation_injective hflat)

theorem finrank_flatOperatorAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Module.finrank ℝ (FlatOperatorAlgebra hflat) =
      apolarHilbertValue lambda 2 4 := by
  rw [← finrank_apolarPieceTwo_eq_hilbert]
  exact LinearEquiv.finrank_eq (flatOperatorEvaluationEquiv hflat)

/-- The degree-three quotient map into the flat operator algebra.  It first
divides a cubic class by `ell`, then uses cyclic evaluation to identify the
degree-two class with its unique multiplication operator. -/
def flatRhoThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Form 3 →ₗ[ℝ] FlatOperatorAlgebra hflat :=
  (flatOperatorEvaluationEquiv hflat).symm.toLinearMap.comp
    ((flatLefschetzEquiv hflat).symm.toLinearMap.comp
      (apolarPieceThreeMk lambda))

@[simp] theorem flatOperatorEvaluation_flatRhoThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f : Form 3) :
    flatOperatorEvaluation hflat (flatRhoThree hflat f) =
      (flatLefschetzEquiv hflat).symm (apolarPieceThreeMk lambda f) := by
  change flatOperatorEvaluation hflat
      ((flatOperatorEvaluationEquiv hflat).symm
        ((flatLefschetzEquiv hflat).symm
          (apolarPieceThreeMk lambda f))) = _
  exact (flatOperatorEvaluationEquiv hflat).apply_symm_apply _

@[simp] theorem flatLefschetzMap_evaluation_flatRhoThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f : Form 3) :
    flatLefschetzMap lambda ell
        (flatOperatorEvaluation hflat (flatRhoThree hflat f)) =
      apolarPieceThreeMk lambda f := by
  rw [flatOperatorEvaluation_flatRhoThree]
  exact (flatLefschetzEquiv hflat).apply_symm_apply _

theorem flatRhoThree_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatRhoThree hflat) := by
  intro r
  let a : ApolarPieceThree lambda :=
    flatLefschetzEquiv hflat (flatOperatorEvaluation hflat r)
  obtain ⟨f, hf⟩ := Submodule.mkQ_surjective
    (leftApolarKernel lambda 3 3) a
  change apolarPieceThreeMk lambda f = a at hf
  refine ⟨f, ?_⟩
  apply (flatOperatorEvaluationEquiv hflat).injective
  change flatOperatorEvaluation hflat (flatRhoThree hflat f) =
    flatOperatorEvaluation hflat r
  rw [flatOperatorEvaluation_flatRhoThree, hf]
  exact (flatLefschetzEquiv hflat).symm_apply_apply
    (flatOperatorEvaluation hflat r)

theorem flatRhoThree_eq_zero_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f : Form 3) :
    flatRhoThree hflat f = 0 ↔
      f ∈ leftApolarKernel lambda 3 3 := by
  constructor
  · intro hf
    have heval := congrArg (flatOperatorEvaluation hflat) hf
    rw [flatOperatorEvaluation_flatRhoThree, map_zero] at heval
    have hmk : apolarPieceThreeMk lambda f = 0 := by
      apply (flatLefschetzEquiv hflat).symm.injective
      simpa using heval
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk
  · intro hf
    have hmk : apolarPieceThreeMk lambda f = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf
    simp [flatRhoThree, hmk]

theorem ker_flatRhoThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    LinearMap.ker (flatRhoThree hflat) =
      leftApolarKernel lambda 3 3 := by
  ext f
  exact flatRhoThree_eq_zero_iff hflat f

@[simp] theorem flatRhoThree_formMul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (q : Form 2) (x : Form 1) :
    flatRhoThree hflat (formMul q x) =
      flatRhoTwo hflat q * flatRhoOne hflat x := by
  rw [mul_comm]
  apply (flatOperatorEvaluationEquiv hflat).injective
  change flatOperatorEvaluation hflat
      (flatRhoThree hflat (formMul q x)) =
    flatMultiplicationOperator hflat x
      (flatOperatorEvaluation hflat (flatRhoTwo hflat q))
  rw [flatOperatorEvaluation_flatRhoThree,
    flatOperatorEvaluation_flatRhoTwo]
  apply hflat.1
  rw [flatLefschetzMap_flatMultiplicationOperator]
  change flatLefschetzEquiv hflat
      ((flatLefschetzEquiv hflat).symm
        (apolarPieceThreeMk lambda (formMul q x))) =
    apolarPieceThreeMk lambda (formMul q x)
  exact (flatLefschetzEquiv hflat).apply_symm_apply _

/-- The degree-two Frobenius pairing before passage to the apolar
quotient: `⟨a,b⟩ = lambda (ell² a b)`. -/
def flatApolarPairingRaw (lambda : ApolarFunctional) (ell : Form 1) :
    Form 2 →ₗ[ℝ] Form 2 →ₗ[ℝ] ℝ where
  toFun a := {
    toFun := fun b ↦
      lambda (formMul (formMul ell ell) (formMul a b)).1
    map_add' := by
      intro b c
      rw [formMul_add_right, formMul_add_right]
      exact map_add lambda _ _
    map_smul' := by
      intro c b
      rw [formMul_smul_right, formMul_smul_right]
      exact map_smul lambda c _ }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    change lambda (formMul (formMul ell ell) (formMul (a + b) c)).1 =
      lambda (formMul (formMul ell ell) (formMul a c)).1 +
        lambda (formMul (formMul ell ell) (formMul b c)).1
    rw [formMul_add_left,
      formMul_add_right]
    exact map_add lambda _ _
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    change lambda (formMul (formMul ell ell) (formMul (c • a) b)).1 =
      c • lambda (formMul (formMul ell ell) (formMul a b)).1
    rw [formMul_smul_left,
      formMul_smul_right]
    exact map_smul lambda c _

@[simp] theorem flatApolarPairingRaw_apply
    (lambda : ApolarFunctional) (ell : Form 1) (a b : Form 2) :
    flatApolarPairingRaw lambda ell a b =
      lambda (formMul (formMul ell ell) (formMul a b)).1 := rfl

theorem flatApolarPairingRaw_comm
    (lambda : ApolarFunctional) (ell : Form 1) :
    ∀ a b, flatApolarPairingRaw lambda ell a b =
      flatApolarPairingRaw lambda ell b a := by
  intro a b
  change lambda (formMul (formMul ell ell) (formMul a b)).1 =
    lambda (formMul (formMul ell ell) (formMul b a)).1
  congr 1
  simp [formMul, mul_comm]

theorem flatApolarPairingRaw_isRefl
    (lambda : ApolarFunctional) (ell : Form 1) :
    (flatApolarPairingRaw lambda ell).IsRefl := by
  intro a b hab
  rw [flatApolarPairingRaw_comm lambda ell b a]
  exact hab

theorem leftApolarKernel_two_le_ker_flatApolarPairingRaw
    (lambda : ApolarFunctional) (ell : Form 1) :
    leftApolarKernel lambda 2 4 ≤
      LinearMap.ker (flatApolarPairingRaw lambda ell) := by
  intro a ha
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro b
  have hz := (mem_leftApolarKernel.mp ha)
    (formMul (formMul ell ell) b)
  simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hz

/-- The induced symmetric pairing on the degree-two apolar quotient. -/
def flatApolarPairing (lambda : ApolarFunctional) (ell : Form 1) :
    ApolarPieceTwo lambda →ₗ[ℝ] ApolarPieceTwo lambda →ₗ[ℝ] ℝ :=
  (flatApolarPairingRaw lambda ell).liftQ₂
    (leftApolarKernel lambda 2 4)
    (leftApolarKernel lambda 2 4)
    (leftApolarKernel_two_le_ker_flatApolarPairingRaw lambda ell)
    ((flatApolarPairingRaw_isRefl lambda ell).ker_flip ▸
      leftApolarKernel_two_le_ker_flatApolarPairingRaw lambda ell)

@[simp] theorem flatApolarPairing_mk
    (lambda : ApolarFunctional) (ell : Form 1) (a b : Form 2) :
    flatApolarPairing lambda ell (apolarPieceTwoMk lambda a)
      (apolarPieceTwoMk lambda b) =
        lambda (formMul (formMul ell ell) (formMul a b)).1 := rfl

theorem flatApolarPairing_comm
    (lambda : ApolarFunctional) (ell : Form 1) :
    ∀ a b, flatApolarPairing lambda ell a b =
      flatApolarPairing lambda ell b a := by
  intro a b
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro a
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) b ?_
  intro b
  exact flatApolarPairingRaw_comm lambda ell a b

/-- Pairing of a cubic quotient class and a quadratic quotient class. -/
def flatApolarPairing23Raw (lambda : ApolarFunctional) (ell : Form 1) :
    Form 3 →ₗ[ℝ] Form 2 →ₗ[ℝ] ℝ where
  toFun a := {
    toFun := fun b ↦ lambda (formMul ell (formMul a b)).1
    map_add' := by
      intro b c
      rw [formMul_add_right, formMul_add_right]
      exact map_add lambda _ _
    map_smul' := by
      intro c b
      rw [formMul_smul_right, formMul_smul_right]
      exact map_smul lambda c _ }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    change lambda (formMul ell (formMul (a + b) c)).1 =
      lambda (formMul ell (formMul a c)).1 +
        lambda (formMul ell (formMul b c)).1
    rw [formMul_add_left,
      formMul_add_right]
    exact map_add lambda _ _
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    change lambda (formMul ell (formMul (c • a) b)).1 =
      c • lambda (formMul ell (formMul a b)).1
    rw [formMul_smul_left,
      formMul_smul_right]
    exact map_smul lambda c _

private theorem leftApolarKernel_three_le_ker_flatApolarPairing23Raw
    (lambda : ApolarFunctional) (ell : Form 1) :
    leftApolarKernel lambda 3 3 ≤
      LinearMap.ker (flatApolarPairing23Raw lambda ell) := by
  intro a ha
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro b
  have hz := (mem_leftApolarKernel.mp ha) (formMul ell b)
  simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hz

private theorem leftApolarKernel_two_le_ker_flip_flatApolarPairing23Raw
    (lambda : ApolarFunctional) (ell : Form 1) :
    leftApolarKernel lambda 2 4 ≤
      LinearMap.ker (flatApolarPairing23Raw lambda ell).flip := by
  intro b hb
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro a
  have hz := (mem_leftApolarKernel.mp hb) (formMul ell a)
  change lambda (formMul ell (formMul a b)).1 = 0
  simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hz

def flatApolarPairing23 (lambda : ApolarFunctional) (ell : Form 1) :
    ApolarPieceThree lambda →ₗ[ℝ] ApolarPieceTwo lambda →ₗ[ℝ] ℝ :=
  (flatApolarPairing23Raw lambda ell).liftQ₂
    (leftApolarKernel lambda 3 3)
    (leftApolarKernel lambda 2 4)
    (leftApolarKernel_three_le_ker_flatApolarPairing23Raw lambda ell)
    (leftApolarKernel_two_le_ker_flip_flatApolarPairing23Raw lambda ell)

@[simp] theorem flatApolarPairing23_mk
    (lambda : ApolarFunctional) (ell : Form 1)
    (a : Form 3) (b : Form 2) :
    flatApolarPairing23 lambda ell (apolarPieceThreeMk lambda a)
      (apolarPieceTwoMk lambda b) =
        lambda (formMul ell (formMul a b)).1 := rfl

/-- The middle apolar pairing after quotienting by its radical. -/
def middleApolarPairing (lambda : ApolarFunctional) :
    ApolarPieceThree lambda →ₗ[ℝ] ApolarPieceThree lambda →ₗ[ℝ] ℝ :=
  let href : (apolarPairingAt lambda 3 3).IsRefl := by
    intro a b hab
    change lambda (a.1 * b.1) = 0 at hab
    change lambda (b.1 * a.1) = 0
    rwa [mul_comm]
  (apolarPairingAt lambda 3 3).liftQ₂
    (leftApolarKernel lambda 3 3)
    (leftApolarKernel lambda 3 3)
    le_rfl (href.ker_flip ▸ le_rfl)

@[simp] theorem middleApolarPairing_mk
    (lambda : ApolarFunctional) (a b : Form 3) :
    middleApolarPairing lambda (apolarPieceThreeMk lambda a)
      (apolarPieceThreeMk lambda b) = lambda (a.1 * b.1) := rfl

theorem flatApolarPairing_eq_pairing23
    (lambda : ApolarFunctional) (ell : Form 1)
    (a b : ApolarPieceTwo lambda) :
    flatApolarPairing lambda ell a b =
      flatApolarPairing23 lambda ell
        (flatLefschetzMap lambda ell a) b := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro a
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) b ?_
  intro b
  change lambda (formMul (formMul ell ell) (formMul a b)).1 =
    lambda (formMul ell (formMul (formMul a ell) b)).1
  congr 1
  simp [formMul, mul_comm, mul_left_comm]

theorem flatApolarPairing23_mul_comm
    (lambda : ApolarFunctional) (ell x : Form 1)
    (a b : ApolarPieceTwo lambda) :
    flatApolarPairing23 lambda ell (apolarMul23 lambda x a) b =
      flatApolarPairing23 lambda ell (apolarMul23 lambda x b) a := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro a
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) b ?_
  intro b
  change lambda (formMul ell (formMul (formMul a x) b)).1 =
    lambda (formMul ell (formMul (formMul b x) a)).1
  congr 1
  simp [formMul, mul_comm, mul_left_comm]

/-- Every linear multiplication generator is self-adjoint for the flat
apolar pairing. -/
theorem flatMultiplicationOperator_selfAdjoint
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1)
    (a b : ApolarPieceTwo lambda) :
    flatApolarPairing lambda ell
        (flatMultiplicationOperator hflat x a) b =
      flatApolarPairing lambda ell a
        (flatMultiplicationOperator hflat x b) := by
  calc
    flatApolarPairing lambda ell
        (flatMultiplicationOperator hflat x a) b =
        flatApolarPairing23 lambda ell
          (flatLefschetzMap lambda ell
            (flatMultiplicationOperator hflat x a)) b :=
      flatApolarPairing_eq_pairing23 lambda ell _ _
    _ = flatApolarPairing23 lambda ell (apolarMul23 lambda x a) b := by
      rw [flatLefschetzMap_flatMultiplicationOperator]
    _ = flatApolarPairing23 lambda ell (apolarMul23 lambda x b) a :=
      flatApolarPairing23_mul_comm lambda ell x a b
    _ = flatApolarPairing23 lambda ell
        (flatLefschetzMap lambda ell
          (flatMultiplicationOperator hflat x b)) a := by
      rw [flatLefschetzMap_flatMultiplicationOperator]
    _ = flatApolarPairing lambda ell
        (flatMultiplicationOperator hflat x b) a :=
      (flatApolarPairing_eq_pairing23 lambda ell _ _).symm
    _ = flatApolarPairing lambda ell a
        (flatMultiplicationOperator hflat x b) :=
      flatApolarPairing_comm lambda ell _ _

theorem middleApolarPairing_flatLefschetzMap
    (lambda : ApolarFunctional) (ell : Form 1)
    (a b : ApolarPieceTwo lambda) :
    middleApolarPairing lambda
        (flatLefschetzMap lambda ell a)
        (flatLefschetzMap lambda ell b) =
      flatApolarPairing lambda ell a b := by
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) a ?_
  intro a
  refine Submodule.Quotient.induction_on
    (leftApolarKernel lambda 2 4) b ?_
  intro b
  change lambda ((formMul a ell).1 * (formMul b ell).1) =
    lambda (formMul (formMul ell ell) (formMul a b)).1
  congr 1
  simp [formMul, mul_comm, mul_left_comm]

/-- Every element of the generated flat operator algebra is self-adjoint
for the apolar pairing. -/
theorem flatOperator_selfAdjoint
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (r : FlatOperatorAlgebra hflat) :
    ∀ a b : ApolarPieceTwo lambda,
      flatApolarPairing lambda ell (r.1 a) b =
        flatApolarPairing lambda ell a (r.1 b) := by
  refine Algebra.adjoin_induction
    (s := Set.range (flatMultiplicationOperator hflat))
    (p := fun z hz ↦ ∀ a b : ApolarPieceTwo lambda,
      flatApolarPairing lambda ell (z a) b =
        flatApolarPairing lambda ell a (z b)) ?_ ?_ ?_ ?_ r.2
  · intro z hz
    obtain ⟨x, rfl⟩ := hz
    intro a b
    exact flatMultiplicationOperator_selfAdjoint hflat x a b
  · intro c a b
    change flatApolarPairing lambda ell (c • a) b =
      flatApolarPairing lambda ell a (c • b)
    simp
  · intro x y hx hy ihx ihy a b
    change flatApolarPairing lambda ell (x a + y a) b =
      flatApolarPairing lambda ell a (x b + y b)
    simp only [map_add, LinearMap.add_apply]
    rw [ihx a b, ihy a b]
  · intro x y hx hy ihx ihy a b
    change flatApolarPairing lambda ell (x (y a)) b =
      flatApolarPairing lambda ell a (x (y b))
    rw [ihx (y a) b, ihy a (x b)]
    have hcomm : x * y = y * x := by
      exact congrArg Subtype.val
        (mul_comm (⟨x, hx⟩ : FlatOperatorAlgebra hflat) ⟨y, hy⟩)
    have happ := LinearMap.congr_fun hcomm b
    change x (y b) = y (x b) at happ
    rw [happ]

/-- The Frobenius functional on the flat operator algebra, obtained by
pairing the cyclic vector with its image. -/
def flatOperatorTau
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    FlatOperatorAlgebra hflat →ₗ[ℝ] ℝ :=
  (flatApolarPairing lambda ell (flatBaseVector ell)).comp
    (flatOperatorEvaluation hflat)

@[simp] theorem flatOperatorTau_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (r : FlatOperatorAlgebra hflat) :
    flatOperatorTau hflat r =
      flatApolarPairing lambda ell (flatBaseVector ell)
        (flatOperatorEvaluation hflat r) := rfl

theorem flatOperatorTau_mul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (r s : FlatOperatorAlgebra hflat) :
    flatOperatorTau hflat (r * s) =
      flatApolarPairing lambda ell
        (flatOperatorEvaluation hflat r)
        (flatOperatorEvaluation hflat s) := by
  change flatApolarPairing lambda ell (flatBaseVector ell)
      (r.1 (s.1 (flatBaseVector ell))) =
    flatApolarPairing lambda ell (r.1 (flatBaseVector ell))
      (s.1 (flatBaseVector ell))
  exact (flatOperator_selfAdjoint hflat r
    (flatBaseVector ell) (s.1 (flatBaseVector ell))).symm

/-- Exact factorization of the middle apolar pairing through the flat
operator algebra. -/
theorem flatOperatorTau_rhoThree_mul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f g : Form 3) :
    flatOperatorTau hflat (flatRhoThree hflat f * flatRhoThree hflat g) =
      lambda (f.1 * g.1) := by
  rw [flatOperatorTau_mul]
  rw [← middleApolarPairing_flatLefschetzMap lambda ell]
  rw [flatLefschetzMap_evaluation_flatRhoThree,
    flatLefschetzMap_evaluation_flatRhoThree]
  exact middleApolarPairing_mk lambda f g

end TernarySextic
