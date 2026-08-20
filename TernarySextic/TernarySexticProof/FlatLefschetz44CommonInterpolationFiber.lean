import TernarySextic.TernarySexticProof.ApolarHilbertBurch44Common
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationEvaluatedBounds
import TernarySextic.TernarySexticProof.FlatLefschetz55InterpolationSyzygies

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The first local constraint in the common-factor `(2,2,3)` branch.

At a nonreal residue, the kernel of degree-one evaluation is a real line.
If two independent linear cofactors multiplied by a common linear factor
both give quadrics which vanish in degree two, the common factor—not both
cofactors—must generate that kernel line. -/

/-- In every `(4,4)` Hilbert branch, not just the coprime one, the five
factor cubics have at least four honest global linear syzygies. -/
theorem four_le_finrank_factorLinearSyzygyKernel_of_hilbert_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4) :
    4 ≤ Module.finrank ℝ
      (LinearMap.ker (factorLinearSyzygyMap u hu)) := by
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (factorLinearSyzygyMap u hu)) ≤ 11 := by
    exact (Submodule.finrank_mono
      (factorLinearSyzygyMap_range_le_quarticApolarKernel hu hfocp)).trans_eq
        (finrank_leftApolarKernel_four_of_hilbert_eq_four h2)
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  have hnullity :=
    (factorLinearSyzygyMap u hu).finrank_range_add_finrank_ker
  rw [hdomain] at hnullity
  omega

/-- Consequently a nonreal `(4,4)` fiber already has residue rank at least
three unless the sharp four-real-dimensional, two-residue-dimensional
exceptional case occurs. -/
theorem evaluatedLinearSyzygySpan_rank_three_or_exceptional_of_hilbert_four
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (huLI : LinearIndependent ℝ u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4) :
    3 ≤ Module.finrank K
        (evaluatedLinearSyzygySpan rho₁ (admissiblePointCubics u hu)) ∨
      (Module.finrank ℝ
          (LinearMap.ker (factorLinearSyzygyMap u hu)) = 4 ∧
        Module.finrank K
          (evaluatedLinearSyzygySpan rho₁
            (admissiblePointCubics u hu)) = 2) := by
  apply evaluatedLinearSyzygySpan_rank_three_or_exceptional
  · exact factorLinearSyzygyEvaluation_injective_of_nonreal
      rho₁ hrho₁ hK u hu huLI
  · exact hK
  · exact four_le_finrank_factorLinearSyzygyKernel_of_hilbert_four
      hu hfocp h2

/-- Two independent linear forms cannot both vanish under an onto
evaluation to a two-dimensional real field. -/
theorem exists_pair_evaluation_ne_zero_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    (a : Fin 2 → Form 1) (haLI : LinearIndependent ℝ a) :
    ∃ j : Fin 2, rho₁ (a j) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hspanLe : Submodule.span ℝ (Set.range a) ≤
      LinearMap.ker rho₁ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (hzero j)
  have hdimLe := Submodule.finrank_mono hspanLe
  have hspanDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range a)) = 2 := by
    rw [finrank_span_eq_card haLI]
    simp
  have hkerDim : Module.finrank ℝ (LinearMap.ker rho₁) = 1 :=
    finrank_ker_formOneEvaluation_eq_one rho₁ hrho₁ hK
  rw [hspanDim, hkerDim] at hdimLe
  omega

/-- In the common-factor quadratic branch, the common factor vanishes at
every nonreal residue of any compatible degree-one/degree-two evaluation. -/
theorem commonQuadraticFactor_evaluation_eq_zero_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2) (ell : Form 1) (a : Fin 2 → Form 1)
    (haLI : LinearIndependent ℝ a)
    (hqa : ∀ j : Fin 2, q j = formMul ell (a j))
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂) :
    rho₁ ell = 0 := by
  obtain ⟨j, hj⟩ :=
    exists_pair_evaluation_ne_zero_of_nonreal rho₁ hrho₁ hK a haLI
  have hqZero : rho₂ (q j) = 0 := LinearMap.mem_ker.mp (hqKer j)
  rw [hqa j, hmul] at hqZero
  exact (mul_eq_zero.mp hqZero).resolve_right hj

/-- More intrinsically, the common quadratic factor spans the entire
degree-one evaluation kernel at a nonreal residue. -/
theorem ker_formOneEvaluation_eq_commonQuadraticFactorLine_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2) (ell : Form 1) (a : Fin 2 → Form 1)
    (hell : ell ≠ 0) (haLI : LinearIndependent ℝ a)
    (hqa : ∀ j : Fin 2, q j = formMul ell (a j))
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂) :
    LinearMap.ker rho₁ = ℝ ∙ ell := by
  have hellZero : rho₁ ell = 0 :=
    commonQuadraticFactor_evaluation_eq_zero_of_nonreal
      rho₁ rho₂ hmul hrho₁ hK q ell a haLI hqa hqKer
  have hlineLe : ℝ ∙ ell ≤ LinearMap.ker rho₁ :=
    (Submodule.span_singleton_le_iff_mem ell (LinearMap.ker rho₁)).2
      (LinearMap.mem_ker.mpr hellZero)
  symm
  apply Submodule.eq_of_le_of_finrank_eq hlineLe
  rw [finrank_span_singleton hell,
    finrank_ker_formOneEvaluation_eq_one rho₁ hrho₁ hK]

end TernarySextic
