import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden00
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden02
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveFirst10
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveFirst12
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveFirst30
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveSecond01
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveSecond03
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveSecond21
import TernarySextic.TernarySexticProof.SmallApolarGrowthMonotonicity
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankFive

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! The five-dimensional cubic Gotzmann equality theorem, assembled from the
nine exact finite shapes, together with its consequences: unconditional
middle Hilbert monotonicity in the gcd-free branch and the unconditional
rank-five interpolation theorem. -/

/-- A five-dimensional ternary cubic subspace with the minimal
nine-dimensional linear shadow has a common nonzero linear factor. -/
theorem cubicSubspace_hasCommonLinearFactor_of_finrank_five_product_nine
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 5)
    (hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 9) :
    CubicSubspaceHasCommonLinearFactor Q := by
  obtain ⟨D, hshape⟩ :=
    exists_reducedCubicShadowData_coordinateTriangleErase_of_five Q hQ hprod
  rcases hshape with
    hshape | hshape | hshape | hshape | hshape | hshape | hshape | hshape |
      hshape
  · apply D.hasCommonLinearFactor_of_homogenizingErase00 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_homogenizingErase02 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_homogenizingErase20 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_firstVariableErase10 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_firstVariableErase12 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_firstVariableErase30 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_secondVariableErase01 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_secondVariableErase03 hshape
    rw [hprod, hshape]; native_decide
  · apply D.hasCommonLinearFactor_of_secondVariableErase21 hshape
    rw [hprod, hshape]; native_decide

/-- The five-dimensional Gotzmann equality statement holds. -/
theorem fiveDimensionalCubicGotzmannEquality :
    HasFiveDimensionalCubicGotzmannEquality :=
  cubicSubspace_hasCommonLinearFactor_of_finrank_five_product_nine

/-- Unconditional residual middle Hilbert monotonicity at an independent,
gcd-free first-order critical point. -/
theorem residual_apolarHilbertValue_two_four_le_three_three
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3 :=
  residual_apolarHilbertValue_two_four_le_three_three_of_gcdFree
    fiveDimensionalCubicGotzmannEquality hu hfocp hli hgcdFree

/-- The rank-five gcd-free branch is closed. -/
theorem gcdFreeRankFlatInterpolation_five :
    HasGcdFreeRankFlatInterpolationTheorem 5 :=
  gcdFreeRankFlatInterpolation_five_of_gotzmannFive
    fiveDimensionalCubicGotzmannEquality

/-- The rank-five gcd-free resolution theorem. -/
theorem gcdFreeRankResolution_five : HasGcdFreeRankResolutionTheorem 5 :=
  gcdFreeRankResolution_of_flatInterpolation gcdFreeRankFlatInterpolation_five

end TernarySextic
