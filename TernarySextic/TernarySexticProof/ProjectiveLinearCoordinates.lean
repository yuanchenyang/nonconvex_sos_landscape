import TernarySextic.TernarySexticProof.TaggedHomogenization
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Projective coordinates for tagged forms

The affine-chart space `Form 1` is the three-dimensional space of honest
projective linear forms: the two visible variables followed by the hidden
homogenizing variable.  This file packages those three forms as a basis.
It is the standard reference basis for transporting the rank-one adapted
point coordinates through every tagged degree. -/

/-- The two visible variables followed by the hidden homogenizing variable. -/
def taggedStandardLinearFamily : Fin 3 → Form 1 :=
  Fin.snoc (fun i : Fin 2 ↦ variableLinearForm i)
    homogenizingLinearForm

@[simp] theorem taggedStandardLinearFamily_zero :
    taggedStandardLinearFamily 0 = variableLinearForm 0 := by
  simp [taggedStandardLinearFamily]

@[simp] theorem taggedStandardLinearFamily_one :
    taggedStandardLinearFamily 1 = variableLinearForm 1 := by
  simpa [taggedStandardLinearFamily] using
    (Fin.snoc_castSucc (n := 2)
      (α := fun _ : Fin 3 ↦ Form 1)
      homogenizingLinearForm (fun i : Fin 2 ↦ variableLinearForm i) 1)

@[simp] theorem taggedStandardLinearFamily_two :
    taggedStandardLinearFamily 2 = homogenizingLinearForm := by
  simpa [taggedStandardLinearFamily] using
    (Fin.snoc_last (n := 2)
      (α := fun _ : Fin 3 ↦ Form 1)
      homogenizingLinearForm (fun i : Fin 2 ↦ variableLinearForm i))

/-- The three standard tagged projective coordinates are independent. -/
theorem taggedStandardLinearFamily_linearIndependent :
    LinearIndependent ℝ taggedStandardLinearFamily := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hp := congrArg Subtype.val hc
  intro i
  fin_cases i
  · have hcoeff := congrArg
        (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) hp
    have hne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simpa [Fin.sum_univ_three,
      taggedStandardLinearFamily_zero, taggedStandardLinearFamily_one,
      taggedStandardLinearFamily_two,
      variableLinearForm, homogenizingLinearForm,
      MvPolynomial.smul_eq_C_mul, hne, hne.symm] using hcoeff
  · have hcoeff := congrArg
        (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) hp
    have hne : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simpa [Fin.sum_univ_three,
      taggedStandardLinearFamily_zero, taggedStandardLinearFamily_one,
      taggedStandardLinearFamily_two,
      variableLinearForm, homogenizingLinearForm,
      MvPolynomial.smul_eq_C_mul, hne, hne.symm] using hcoeff
  · have hcoeff := congrArg
        (MvPolynomial.coeff (0 : Fin 2 →₀ ℕ)) hp
    simpa [Fin.sum_univ_three,
      taggedStandardLinearFamily_zero, taggedStandardLinearFamily_one,
      taggedStandardLinearFamily_two,
      variableLinearForm, homogenizingLinearForm,
      MvPolynomial.smul_eq_C_mul] using hcoeff

/-- The standard tagged projective coordinates, packaged as a basis. -/
noncomputable def taggedStandardLinearBasis :
    Module.Basis (Fin 3) ℝ (Form 1) :=
  basisOfLinearIndependentOfCardEqFinrank
    taggedStandardLinearFamily_linearIndependent (by
      rw [Fintype.card_fin, finrank_form_one])

@[simp] theorem taggedStandardLinearBasis_apply (i : Fin 3) :
    taggedStandardLinearBasis i = taggedStandardLinearFamily i := by
  exact congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank
      taggedStandardLinearFamily_linearIndependent
      (by rw [Fintype.card_fin, finrank_form_one])) i

/-- Honest homogenization sends the tagged standard linear basis to the
three polynomial variables. -/
@[simp] theorem homogenizeForm_taggedStandardLinearFamily (i : Fin 3) :
    homogenizeForm (taggedStandardLinearFamily i) = MvPolynomial.X i := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (taggedStandardLinearFamily i)
  · exact MvPolynomial.isHomogeneous_X ℝ i
  · rw [dehomogenize_homogenizeForm]
    fin_cases i <;>
      simp [variableLinearForm, homogenizingLinearForm]

end TernarySextic
