import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationDependentNormalChart

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The unconditional nonreal residue bound in the coprime `(4,4)`
branch.

The five canonical cofactor columns of five independent cubics span a
hyperplane in the six-dimensional space of pairs of linear forms.  A
nonzero normal functional to that hyperplane exists by finite-dimensional
duality.  The independent/dependent normal dichotomy proved in the chart
files then supplies three independent evaluated honest row--Koszul
syzygies. -/

/-- At a two-dimensional real residue field, the honest row--Koszul
residue span of any five-dimensional hyperplane in the cubic part of a
coprime quadratic complete intersection has dimension at least three. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂)
    (u : Fin 5 → Form 3)
    (huLI : LinearIndependent ℝ u)
    (huRange : ∀ i, u i ∈
      LinearMap.range (quadraticPairProductMap q)) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap
              (quadraticPairCofactors q u huRange)) ↦
        coordinatewiseFormOneEvaluation rho₁
          (z : Fin 5 → Form 1))) := by
  obtain ⟨L, hL, hkerL⟩ :=
    exists_cofactorHyperplaneFunctional q u huRange huLI
  obtain ⟨kernelGenerator, hkernelGenerator, hker₁⟩ :=
    exists_kernel_generator_formOneEvaluation rho₁ hrho₁ hK
  apply
    three_le_finrank_coprimeRowSyzygySpan_of_nonzeroCofactorFunctional
      rho₁ rho₂ hmul hrho₁ hrho₂ hK q hnoCommon hqKer
      (quadraticPairCofactors q u huRange) L hL
      _ kernelGenerator hkernelGenerator hker₁
  simpa only [quadraticPairCofactorSpan] using hkerL

end TernarySextic
