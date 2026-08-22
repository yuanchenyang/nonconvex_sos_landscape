import TernarySextic.TernarySexticProof.BinaryFlatIdempotentRangeFiber
import TernarySextic.TernarySexticProof.BinaryFlatSaturatedResidueEndpoints
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationCore

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Split-ideal exactness for flat cofactor relations -/

/-- Idempotent splitting of every maximal ideal removes the range-fiber
obstruction for every two-row flat cofactor presentation. -/
theorem hasFlatCofactorRangeFiberExactness_of_idempotentGeneratedMaximalIdeals
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat)) :
    HasFlatCofactorRangeFiberExactness (hflat := hflat) a := by
  intro m d hd
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  obtain ⟨c, hcResidue⟩ := exists_maximalResidueVector_eq m d
  obtain ⟨e, he, hm⟩ := hsplit m
  have hdZero :
      twoRowRelationMap (maximalResidueCofactorMatrix a m) d = 0 := by
    apply LinearMap.mem_ker.mp
    exact hd
  have hcImage : ∀ j : Fin 2,
      flatCofactorRelationMap a c j ∈ m.asIdeal := by
    intro j
    refine (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)
      (x := flatCofactorRelationMap a c j)).mp ?_
    change flatMaximalResidueQuotientMk hflat m
      (flatCofactorRelationMap a c j) = 0
    rw [← twoRowRelationMap_maximalResidueVector a m c j,
      hcResidue]
    exact congrFun hdZero j
  obtain ⟨k, hkZero, hkResidue⟩ :=
    @exists_exact_twoRow_kernel_same_residue_of_idempotentGenerator
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (flatCofactorRelationMap a) m e he hm c hcImage
  exact ⟨k, hkZero, hkResidue.trans hcResidue⟩

/-- Every full two-row cofactor residue kernel contains a nonisotropic
vector.  This part needs no splitting: five coordinates subject to two
equations leave dimension at least three, and two is nonzero in every flat
operator residue field. -/
theorem hasNonisotropicFlatCofactorResidues_of_flatOperator
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1) :
    HasNonisotropicFlatCofactorResidues (hflat := hflat) a := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let D := flatCofactorResidueRelationSpace a m
  have hdim : 3 ≤ Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) D := by
    exact finrank_ker_twoRowRelationMap_ge_three
      (maximalResidueCofactorMatrix a m)
  obtain ⟨d, hd, hdSq⟩ :=
    exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
      (two_ne_zero_flatOperatorMaximalResidue m) D hdim
  exact ⟨d, hd, hdSq⟩

/-- The idempotent direct-factor theorem supplies the range-fiber
exactness input to the standard cofactor interpolation assembly. -/
def flatSyzygyInterpolationData_of_idempotentGeneratedMaximalIdeals
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1}
    {hflat : IsFlatLefschetzForm (residualFunctional B p u) ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat))
    (hrealize : HasFlatCofactorSyzygyRealization
      B p u ell hflat a) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_cofactor_exactness a
    (hasFlatCofactorRangeFiberExactness_of_idempotentGeneratedMaximalIdeals
      a hsplit)
    (hasNonisotropicFlatCofactorResidues_of_flatOperator a)
    hrealize

end TernarySextic
