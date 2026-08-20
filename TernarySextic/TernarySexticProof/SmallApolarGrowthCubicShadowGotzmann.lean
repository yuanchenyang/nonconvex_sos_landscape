import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannSecondFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! The six-dimensional cubic Gotzmann equality theorem. -/

/-- A six-dimensional ternary cubic subspace with the minimal ten-dimensional
linear shadow has a common nonzero linear factor. -/
theorem cubicSubspace_hasCommonLinearFactor_of_finrank_six_product_ten
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 6)
    (hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10) :
    CubicSubspaceHasCommonLinearFactor Q := by
  obtain ⟨D, hshape | hshape | hshape⟩ :=
    exists_reducedCubicShadowData_coordinateTriangle_of_six Q hQ hprod
  · apply D.hasCommonLinearFactor_of_homogenizing hshape
    calc
      Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10 := hprod
      _ = (cubicExponentShadow D.exponentSet).card := by
        rw [hshape]
        native_decide
  · apply D.hasCommonLinearFactor_of_firstVariable hshape
    calc
      Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10 := hprod
      _ = (cubicExponentShadow D.exponentSet).card := by
        rw [hshape]
        native_decide
  · apply D.hasCommonLinearFactor_of_secondVariable hshape
    calc
      Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10 := hprod
      _ = (cubicExponentShadow D.exponentSet).card := by
        rw [hshape]
        native_decide

end TernarySextic
