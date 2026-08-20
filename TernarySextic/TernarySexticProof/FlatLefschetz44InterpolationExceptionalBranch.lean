import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationQuadraticChart

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Completion of the independent-normal exceptional nonreal branch.

The hypotheses say that the five cofactor columns span the hyperplane
`ker L`, both row components of `L` vanish on the real evaluation-kernel
line `n`, and those row components are independent.  The preceding chart
files then construct and transport three explicit honest row--Koszul
syzygies.  Coprimality is used exactly once: it prevents both transverse
coefficients of the quadratic pair from vanishing. -/

/-- If the common kernel of two independent normal rows is visible at the
residue, three transported row-zero syzygies suffice. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_visibleCommonNormalKernel
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker₁ : LinearMap.ker rho₁ = ℝ ∙ kernelGenerator)
    (hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ)))
    (hvisible : cofactorLeftFunctional L kernelGenerator ≠ 0 ∨
      cofactorRightFunctional L kernelGenerator ≠ 0) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho₁
          (s : Fin 5 → Form 1))) := by
  obtain ⟨n, x, y, hn, hLeftN, hRightN,
      hLeftX, hRightX, hLeftY, hRightY, hlin⟩ :=
    exists_commonKernel_dual_basis
      (cofactorLeftFunctional L) (cofactorRightFunctional L) hnormalLI
  have hnEval : rho₁ n ≠ 0 :=
    commonNormalKernel_evaluation_ne_zero rho₁ kernelGenerator
      hkernelGenerator hker₁
      (cofactorLeftFunctional L) (cofactorRightFunctional L)
      n hn hLeftN hRightN hvisible
  obtain ⟨D, hD⟩ := exists_exceptionalChartCofactorChangeMatrix
    a L hcofactorKernel n x y hLeftN hRightN
      hLeftX hRightX hLeftY hRightY
  exact three_le_finrank_rowSyzygySpan_of_chartKernel_ne_zero
    rho₁ q a D n x y hnEval hlin hD

/-- The independent-normal, both-rows-vanish exceptional branch has the
required residue rank three. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_exceptionalNormal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (n : Form 1) (hn : n ≠ 0)
    (hker₁ : LinearMap.ker rho₁ = ℝ ∙ n)
    (hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ)))
    (hLeftN : cofactorLeftFunctional L n = 0)
    (hRightN : cofactorRightFunctional L n = 0) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho₁
          (s : Fin 5 → Form 1))) := by
  obtain ⟨x, y, theta, eta,
      hLeftX, hRightX, hLeftY, hRightY,
      hlin, htheta, heta, hnEval, hxEval, hyEval⟩ :=
    exists_scaled_nonreal_dual_normal_chart rho₁ n hn hker₁
      (cofactorLeftFunctional L) (cofactorRightFunctional L)
      hnormalLI hLeftN hRightN
  obtain ⟨D, hD⟩ := exists_exceptionalChartCofactorChangeMatrix
    a L hcofactorKernel n x y hLeftN hRightN
      hLeftX hRightX hLeftY hRightY
  obtain ⟨A, B, hthetaRelation⟩ :=
    exists_real_quadratic_relation_of_nonreal hK theta htheta
  have hgKer : exceptionalChartBinaryQuadric A B x y ∈
      LinearMap.ker rho₂ :=
    exceptionalChartBinaryQuadric_mem_ker rho₁ rho₂ hmul
      A B x y theta eta hxEval hyEval hthetaRelation
  have hgTransverse : exceptionalChartBinaryQuadric A B x y ∉
      linearFactorQuadrics n :=
    exceptionalChartBinaryQuadric_not_mem_linearFactorQuadrics
      A B n x y hlin
  obtain ⟨r₀, r₁, l₀, l₁, hq₀, hq₁⟩ :=
    exists_quadraticPair_exceptionalChart_decomposition
      rho₁ rho₂ hmul hrho₂ hK n hn hnEval A B x y
      hgKer hgTransverse q hqKer
  have hr : r₀ ≠ 0 ∨ r₁ ≠ 0 := by
    by_contra hzero
    have hr₀ : r₀ = 0 := by
      by_contra hr₀
      exact hzero (Or.inl hr₀)
    have hr₁ : r₁ = 0 := by
      by_contra hr₁
      exact hzero (Or.inr hr₁)
    apply hnoCommon
    apply quadraticPairHasCommonLinearFactor_of_mem_linearFactorQuadrics hn
    intro j
    fin_cases j
    · refine ⟨l₀, ?_⟩
      simpa [hr₀] using hq₀.symm
    · refine ⟨l₁, ?_⟩
      simpa [hr₁] using hq₁.symm
  exact three_le_finrank_rowSyzygySpan_of_exceptionalChartBasis
    rho₁ q a D A B r₀ r₁ n x y l₀ l₁ theta eta
      htheta heta hnEval hxEval hyEval hr hlin hD hq₀ hq₁

/-- For independent cofactor-normal rows, the visible common-kernel chart
and the transverse exceptional chart cover all nonreal fibers. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_independentNormal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker₁ : LinearMap.ker rho₁ = ℝ ∙ kernelGenerator)
    (hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho₁
          (s : Fin 5 → Form 1))) := by
  by_cases hLeft : cofactorLeftFunctional L kernelGenerator = 0
  · by_cases hRight : cofactorRightFunctional L kernelGenerator = 0
    · exact three_le_finrank_coprimeRowSyzygySpan_of_exceptionalNormal
        rho₁ rho₂ hmul hrho₂ hK q hnoCommon hqKer a L
        hcofactorKernel kernelGenerator hkernelGenerator hker₁
        hnormalLI hLeft hRight
    · exact
        three_le_finrank_coprimeRowSyzygySpan_of_visibleCommonNormalKernel
          rho₁ q a L hcofactorKernel kernelGenerator hkernelGenerator
          hker₁ hnormalLI (Or.inr hRight)
  · exact
      three_le_finrank_coprimeRowSyzygySpan_of_visibleCommonNormalKernel
        rho₁ q a L hcofactorKernel kernelGenerator hkernelGenerator
        hker₁ hnormalLI (Or.inl hLeft)

end TernarySextic
