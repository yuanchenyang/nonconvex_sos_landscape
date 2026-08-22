import TernarySextic.TernarySexticProof.SmallApolarGrowthMacaulaySharp
import TernarySextic.TernarySexticProof.SmallApolarGrowth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Middle Hilbert monotonicity `h₂ ≤ h₃` for sextic apolar functionals whose
cubic apolar kernel has no common linear factor.  Everything is reduced to
the five-dimensional Gotzmann equality theorem, which is taken here as an
explicit hypothesis and discharged in
`SmallApolarGrowthCubicShadowGotzmannFiveAssembly`. -/

/-- The five-dimensional minimal-shadow equality statement. -/
def HasFiveDimensionalCubicGotzmannEquality : Prop :=
  ∀ Q : Submodule ℝ (Form 3),
    Module.finrank ℝ Q = 5 →
    Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 9 →
    CubicSubspaceHasCommonLinearFactor Q

/-- A zero middle Hilbert value forces the degree-two value to vanish. -/
theorem apolarHilbertValue_two_four_eq_zero_of_three_three_eq_zero
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 0) :
    apolarHilbertValue lambda 2 4 = 0 := by
  have hK3dim : Module.finrank ℝ (leftApolarKernel lambda 3 3) = 10 := by
    have := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hK3top : leftApolarKernel lambda 3 3 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hK3dim, finrank_form_three]
  have hK4top : leftApolarKernel lambda 4 2 = ⊤ := by
    apply top_unique
    rw [← submoduleProduct_top_eq_top 3 1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    apply formMul_mem_leftApolarKernel (x.1 : Form 3) (x.2 : Form 1)
    rw [hK3top]
    trivial
  have hK4dim : Module.finrank ℝ (leftApolarKernel lambda 4 2) = 15 := by
    rw [hK4top, finrank_top, finrank_form_four]
  have := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

/-- The ascending `(6,5)` middle Hilbert pair is a five-dimensional
minimal-shadow equality case, hence forces a common linear factor of the
cubic apolar kernel. -/
theorem cubicApolarKernel_commonFactor_of_hilbert_six_five
    (hfive : HasFiveDimensionalCubicGotzmannEquality)
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 6)
    (h3 : apolarHilbertValue lambda 3 3 = 5) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  let Q := leftApolarKernel lambda 3 3
  have hQ : Module.finrank ℝ Q = 5 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    dsimp only [Q]
    omega
  have hK4 : Module.finrank ℝ (leftApolarKernel lambda 4 2) = 9 := by
    have hdim := finrank_quarticApolarKernel_add_hilbertValue_two lambda
    omega
  have hprodLower : 9 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) :=
    finrank_submoduleProduct_cubic_linears_ge_nine_of_finrank_five Q hQ
  have hprodUpper : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) ≤ 9 := by
    calc
      Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) ≤
          Module.finrank ℝ (leftApolarKernel lambda 4 2) :=
        Submodule.finrank_mono
          (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
            lambda)
      _ = 9 := hK4
  have hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 9 := by
    omega
  have hcommon := hfive Q hQ hprod
  simpa [Q, CubicSubspaceHasCommonLinearFactor,
    CubicApolarKernelHasCommonLinearFactor] using hcommon

/-- Middle value five bounds the degree-two value by six outright. -/
theorem apolarHilbertValue_two_four_le_six_of_three_three_eq_five
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 5) :
    apolarHilbertValue lambda 2 4 ≤ 6 := by
  have hK3 : Module.finrank ℝ
      (leftApolarKernel lambda 3 3) = 5 := by
    have hdim := finrank_cubicApolarKernel_add_hilbertValue lambda
    omega
  have hprod :=
    finrank_submoduleProduct_cubic_linears_ge_nine_of_finrank_five
      (leftApolarKernel lambda 3 3) hK3
  have hprodLe := Submodule.finrank_mono
    (submoduleProduct_cubicApolarKernel_linears_le_quarticApolarKernel
      lambda)
  have hK4lower : 9 ≤ Module.finrank ℝ
      (leftApolarKernel lambda 4 2) := hprod.trans hprodLe
  have hK4 := finrank_quarticApolarKernel_add_hilbertValue_two lambda
  omega

/-- Middle Hilbert monotonicity for functionals whose middle value is at
most five and whose cubic apolar kernel has no common linear factor. -/
theorem apolarHilbertValue_two_four_le_three_three_of_noCommonFactor
    (hfive : HasFiveDimensionalCubicGotzmannEquality)
    (lambda : ApolarFunctional)
    (hsmall : apolarHilbertValue lambda 3 3 ≤ 5)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    apolarHilbertValue lambda 2 4 ≤ apolarHilbertValue lambda 3 3 := by
  have hcases : apolarHilbertValue lambda 3 3 = 0 ∨
      apolarHilbertValue lambda 3 3 = 1 ∨
      apolarHilbertValue lambda 3 3 = 2 ∨
      apolarHilbertValue lambda 3 3 = 3 ∨
      apolarHilbertValue lambda 3 3 = 4 ∨
      apolarHilbertValue lambda 3 3 = 5 := by
    omega
  rcases hcases with h3 | h3 | h3 | h3 | h3 | h3
  · rw [h3]
    exact (apolarHilbertValue_two_four_eq_zero_of_three_three_eq_zero
      lambda h3).le
  · rw [h3]
    exact apolarHilbertValue_two_four_le_one_of_three_three_eq_one lambda h3
  · rw [h3]
    exact apolarHilbertValue_two_four_le_two_of_three_three_eq_two lambda h3
  · rw [h3]
    exact apolarHilbertValue_two_four_le_three_of_three_three_eq_three
      lambda h3
  · rw [h3]
    have hle :=
      apolarHilbertValue_two_four_le_five_of_three_three_eq_four lambda h3
    have hne : apolarHilbertValue lambda 2 4 ≠ 5 := by
      intro h2
      exact hnoCommon
        (cubicApolarKernel_commonFactor_of_hilbert_five_four lambda h2 h3)
    omega
  · rw [h3]
    have hle :=
      apolarHilbertValue_two_four_le_six_of_three_three_eq_five lambda h3
    have hne : apolarHilbertValue lambda 2 4 ≠ 6 := by
      intro h2
      exact hnoCommon
        (cubicApolarKernel_commonFactor_of_hilbert_six_five hfive
          lambda h2 h3)
    omega

/-- Residual middle Hilbert monotonicity at an independent, gcd-free
first-order critical point. -/
theorem residual_apolarHilbertValue_two_four_le_three_three_of_gcdFree
    (hfive : HasFiveDimensionalCubicGotzmannEquality)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3 :=
  apolarHilbertValue_two_four_le_three_three_of_noCommonFactor hfive
    (residualFunctional B p u)
    (residual_apolarHilbertValue_three_three_le_five hu hfocp hli)
    (no_cubicApolarKernelCommonFactor_of_gcdFree hu hfocp hgcdFree)

end TernarySextic
