import TernarySextic.TernarySexticProof.GcdFreeApolar55
import TernarySextic.TernarySexticProof.SmallApolarGrowthMacaulay
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmann

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Sharp equality consequences of the ternary cubic Macaulay bound. -/

/-- The descending Hilbert pair `(h₂,h₃)=(5,4)` is a six-dimensional
minimal-shadow equality case, hence forces a common linear factor of the
whole cubic apolar kernel. -/
theorem cubicApolarKernel_commonFactor_of_hilbert_five_four
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (h3 : apolarHilbertValue lambda 3 3 = 4) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  let Q := leftApolarKernel lambda 3 3
  have hQ : Module.finrank ℝ Q = 6 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    dsimp only [Q]
    omega
  have hK4 : Module.finrank ℝ (leftApolarKernel lambda 4 2) = 10 := by
    have hdim := finrank_quarticApolarKernel_add_hilbertValue_two lambda
    omega
  have hprodLower : 10 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) :=
    finrank_submoduleProduct_cubic_linears_ge_ten_of_finrank_six Q hQ
  have hprodUpper : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) ≤ 10 := by
    calc
      Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) ≤
          Module.finrank ℝ (leftApolarKernel lambda 4 2) :=
        Submodule.finrank_mono
          (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
            lambda)
      _ = 10 := hK4
  have hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10 := by
    omega
  have hcommon :=
    cubicSubspace_hasCommonLinearFactor_of_finrank_six_product_ten
      Q hQ hprod
  simpa [Q, CubicSubspaceHasCommonLinearFactor,
    CubicApolarKernelHasCommonLinearFactor] using hcommon

/-- The structural gcd-free hypothesis excludes the descending `(5,4)`
middle Hilbert pair at a residual first-order critical point. -/
theorem not_hilbert_five_four_of_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    ¬ (apolarHilbertValue (residualFunctional B p u) 2 4 = 5 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 4) := by
  rintro ⟨h2, h3⟩
  exact (no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree)
    (cubicApolarKernel_commonFactor_of_hilbert_five_four
      (residualFunctional B p u) h2 h3)

end TernarySextic
