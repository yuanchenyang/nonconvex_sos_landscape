import TernarySextic.TernarySexticProof.FlatLefschetz
import TernarySextic.TernarySexticProof.HomogeneousQuadraticCI
import TernarySextic.TernarySexticProof.QuadraticPairs

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The complete-intersection `(4,4)` branch.  This file keeps the
projective regular-form argument independent of any particular choice of a
basis for the quadratic apolar kernel. -/

/-- Multiply a pair of quadrics by a pair of linear coefficients. -/
def quadraticPairProductMap (q : Fin 2 → Form 2) :
    (Fin 2 → Form 1) →ₗ[ℝ] Form 3 where
  toFun a := formMul (q 0) (a 0) + formMul (q 1) (a 1)
  map_add' := by
    intro a b
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r a
    simp [formMul_smul_right]

@[simp] theorem quadraticPairProductMap_apply
    (q : Fin 2 → Form 2) (a : Fin 2 → Form 1) :
    quadraticPairProductMap q a =
      formMul (q 0) (a 0) + formMul (q 1) (a 1) := rfl

/-- A coprime quadratic complete-intersection presentation of the cubic
apolar kernel supplies a flat Lefschetz form.  The proof chooses a true
homogeneous regular linear form, transports it back to a tagged form, and
uses the homogeneous degree-two part of the pair ideal to prove the apolar
colon equality. -/
theorem exists_flatLefschetzForm_of_coprime_quadraticPair
    {lambda : ApolarFunctional} {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqmem : ∀ i, q i ∈ leftApolarKernel lambda 2 4)
    (hcubic : LinearMap.range (quadraticPairProductMap q) =
      leftApolarKernel lambda 3 3)
    (hflatHilbert : apolarHilbertValue lambda 2 4 =
      apolarHilbertValue lambda 3 3) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  let Q₀ : HomogeneousPolynomial := homogenizeForm (q 0)
  let Q₁ : HomogeneousPolynomial := homogenizeForm (q 1)
  have hQ₁ne : Q₁ ≠ 0 := by
    intro hzero
    exact LinearIndependent.ne_zero (1 : Fin 2) hqLI
      (homogenizeForm_injective 2 (by simpa [Q₁] using hzero))
  have hrel : IsRelPrime Q₀ Q₁ := by
    exact homogenizedQuadraticPair_isRelPrime hqLI hnoCommon
  obtain ⟨ellH, hellRegular⟩ :=
    exists_homogeneousPair_regular_linear_form hQ₁ne hrel
  obtain ⟨ell, hellHom⟩ :=
    exists_form_homogenizeForm_eq_of_isHomogeneous ellH.2
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell
    hflatHilbert ?_⟩
  apply le_antisymm
  · intro f hf
    change formMul f ell ∈ leftApolarKernel lambda 3 3 at hf
    rw [← hcubic] at hf
    obtain ⟨a, ha⟩ := hf
    have hproductMem : ellH.1 * homogenizeForm f ∈
        homogeneousPairIdeal Q₀ Q₁ := by
      apply mem_homogeneousPairIdeal_iff.mpr
      refine ⟨homogenizeForm (a 0), homogenizeForm (a 1), ?_⟩
      have hhom := congrArg (@homogenizeForm 3) ha
      simp only [quadraticPairProductMap_apply, homogenizeForm_add,
        homogenizeForm_formMul] at hhom
      rw [← hellHom]
      simpa [Q₀, Q₁, mul_comm] using hhom.symm
    have hfMemIdeal : homogenizeForm f ∈
        homogeneousPairIdeal Q₀ Q₁ :=
      mem_homogeneousPairIdeal_of_regular_linear_mul_mem
        hellRegular hproductMem
    obtain ⟨c₀, c₁, hcoeff⟩ :=
      eq_C_mul_pair_of_isHomogeneous_two_of_mem_ideal
        (homogenizeForm_isHomogeneous (q 0))
        (homogenizeForm_isHomogeneous (q 1))
        (homogenizeForm_isHomogeneous f) hfMemIdeal
    have hfEq : f = c₀ • q 0 + c₁ • q 1 := by
      apply Subtype.ext
      have hdehom := congrArg dehomogenizeHomPoly hcoeff
      simp only [dehomogenize_homogenizeForm, map_add, map_mul] at hdehom
      simpa [Q₀, Q₁, dehomogenizeHomPoly,
        MvPolynomial.smul_eq_C_mul] using hdehom
    rw [hfEq]
    exact (leftApolarKernel lambda 2 4).add_mem
      ((leftApolarKernel lambda 2 4).smul_mem c₀ (hqmem 0))
      ((leftApolarKernel lambda 2 4).smul_mem c₁ (hqmem 1))
  · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell

end TernarySextic
