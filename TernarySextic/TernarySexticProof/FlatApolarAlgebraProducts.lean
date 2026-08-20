import TernarySextic.TernarySexticProof.FlatApolarAlgebra

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Compatibility of multiplication in the dehomogenized flat operator
algebra with multiplication from degree three to degree four in the graded
apolar quotient. -/

/-- Multiplying the flat algebra classes of a linear form and a cubic,
evaluating at the cyclic vector, and rehomogenizing by `ell` gives the
degree-four apolar class of their polynomial product. -/
theorem apolarMul34_flatOperatorProduct
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Form 3) (x : Form 1) :
    apolarMul34 lambda ell
        (flatLefschetzMap lambda ell
          (flatOperatorEvaluation hflat
            (flatRhoOne hflat x * flatRhoThree hflat f))) =
      apolarPieceFourMk lambda (formMul f x) := by
  have heval :
      flatOperatorEvaluation hflat
          (flatRhoOne hflat x * flatRhoThree hflat f) =
        flatMultiplicationOperator hflat x
          (flatOperatorEvaluation hflat (flatRhoThree hflat f)) := rfl
  rw [heval, flatLefschetzMap_flatMultiplicationOperator]
  calc
    apolarMul34 lambda ell
        (apolarMul23 lambda x
          (flatOperatorEvaluation hflat (flatRhoThree hflat f))) =
        apolarMul34 lambda x
          (apolarMul23 lambda ell
            (flatOperatorEvaluation hflat (flatRhoThree hflat f))) :=
      apolarMul34_apolarMul23_comm lambda ell x
        (flatOperatorEvaluation hflat (flatRhoThree hflat f))
    _ = apolarMul34 lambda x (apolarPieceThreeMk lambda f) := by
      rw [apolarMul23_eq_flatLefschetzMap,
        flatLefschetzMap_evaluation_flatRhoThree]
    _ = apolarPieceFourMk lambda (formMul f x) :=
      apolarMul34_mk lambda x f

/-- A cubic-times-linear product is zero in degree four exactly when the
corresponding product vanishes in the flat operator algebra. -/
theorem flatRhoOne_mul_flatRhoThree_eq_zero_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Form 3) (x : Form 1) :
    flatRhoOne hflat x * flatRhoThree hflat f = 0 ↔
      formMul f x ∈ leftApolarKernel lambda 4 2 := by
  constructor
  · intro hzero
    have hfour := apolarMul34_flatOperatorProduct hflat f x
    have hmk : apolarPieceFourMk lambda (formMul f x) = 0 := by
      rw [hzero] at hfour
      simpa using hfour.symm
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk
  · intro hmem
    have hmk : apolarPieceFourMk lambda (formMul f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have hfour := apolarMul34_flatOperatorProduct hflat f x
    have hapolar :
        apolarMul34 lambda ell
          (flatLefschetzMap lambda ell
            (flatOperatorEvaluation hflat
              (flatRhoOne hflat x * flatRhoThree hflat f))) = 0 :=
      hfour.trans hmk
    have hflatZero :
        flatLefschetzMap lambda ell
          (flatOperatorEvaluation hflat
            (flatRhoOne hflat x * flatRhoThree hflat f)) = 0 :=
      (apolarMul34_injective_of_flat hflat) (by simpa using hapolar)
    have hevalZero :
        flatOperatorEvaluation hflat
          (flatRhoOne hflat x * flatRhoThree hflat f) = 0 :=
      hflat.1 (by simpa using hflatZero)
    exact flatOperatorEvaluation_injective hflat (by simpa using hevalZero)

/-- Commutative-order variant used by the two-row relation map. -/
theorem flatRhoThree_mul_flatRhoOne_eq_zero_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Form 3) (x : Form 1) :
    flatRhoThree hflat f * flatRhoOne hflat x = 0 ↔
      formMul f x ∈ leftApolarKernel lambda 4 2 := by
  rw [mul_comm]
  exact flatRhoOne_mul_flatRhoThree_eq_zero_iff hflat f x

/-- A two-row relation among the flat classes of cubic representatives
means that the corresponding sum of cubic-times-linear products belongs to
the degree-four apolar kernel. -/
theorem sum_formMul_mem_leftApolarKernel_four_of_flat_relation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Fin 5 → Form 3) (a : Fin 5 → Form 1)
    (hrelation :
      ∑ i : Fin 5,
        flatRhoThree hflat (f i) * flatRhoOne hflat (a i) = 0) :
    (∑ i : Fin 5, formMul (f i) (a i)) ∈
      leftApolarKernel lambda 4 2 := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change apolarPieceFourMk lambda
      (∑ i : Fin 5, formMul (f i) (a i)) = 0
  rw [map_sum]
  calc
    (∑ i : Fin 5, apolarPieceFourMk lambda (formMul (f i) (a i))) =
        ∑ i : Fin 5,
          apolarMul34 lambda ell
            (flatLefschetzMap lambda ell
              (flatOperatorEvaluation hflat
                (flatRhoOne hflat (a i) * flatRhoThree hflat (f i)))) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (apolarMul34_flatOperatorProduct hflat (f i) (a i)).symm
    _ = apolarMul34 lambda ell
        (flatLefschetzMap lambda ell
          (flatOperatorEvaluation hflat
            (∑ i : Fin 5,
              flatRhoOne hflat (a i) * flatRhoThree hflat (f i)))) := by
      simp
    _ = 0 := by
      rw [show (∑ i : Fin 5,
          flatRhoOne hflat (a i) * flatRhoThree hflat (f i)) = 0 by
        simpa [mul_comm] using hrelation]
      simp

end TernarySextic
