import TernarySextic.TernarySexticProof.FlatLefschetz44CommonInterpolationDividedHyperplane

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! Evaluation of the common-branch divided hyperplane.

At a nonreal residue, multiplication by the two independent linear
cofactors followed by quadratic evaluation is onto the two-dimensional
residue field.  Its kernel therefore has real dimension four.  If every
member of the four-dimensional divided hyperplane vanished at the residue,
the underlying cofactor-coordinate map would identify that hyperplane with
the whole evaluation kernel.  This is impossible: the nonzero Koszul column
belongs to the latter kernel but maps to the zero divided quadric. -/

/-- Multiply a pair of linear forms by a fixed linear pair and evaluate the
resulting quadric. -/
def linearPairProductEvaluationMap
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₂ : Form 2 →ₗ[ℝ] K) (a : Fin 2 → Form 1) :
    (Fin 2 → Form 1) →ₗ[ℝ] K :=
  rho₂.comp (linearPairProductMap a)

@[simp] theorem linearPairProductEvaluationMap_apply
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₂ : Form 2 →ₗ[ℝ] K) (a v : Fin 2 → Form 1) :
    linearPairProductEvaluationMap rho₂ a v =
      rho₂ (linearPairProductMap a v) := rfl

/-- At a nonreal residue, an independent pair of linear cofactors already
generates every residue value through quadratic products. -/
theorem linearPairProductEvaluationMap_surjective_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    (a : Fin 2 → Form 1) (haLI : LinearIndependent ℝ a) :
    Function.Surjective (linearPairProductEvaluationMap rho₂ a) := by
  obtain ⟨j, hj⟩ :=
    exists_pair_evaluation_ne_zero_of_nonreal rho₁ hrho₁ hK a haLI
  intro y
  obtain ⟨x, hx⟩ := hrho₁ ((rho₁ (a j))⁻¹ * y)
  fin_cases j
  · refine ⟨![x, 0], ?_⟩
    have hj₀ : rho₁ (a 0) ≠ 0 := by simpa using hj
    simp [linearPairProductEvaluationMap, linearPairProductMap,
      hmul, hx]
    rw [← mul_assoc, mul_inv_cancel₀ hj₀, one_mul]
  · refine ⟨![0, x], ?_⟩
    have hj₁ : rho₁ (a 1) ≠ 0 := by simpa using hj
    simp [linearPairProductEvaluationMap, linearPairProductMap,
      hmul, hx]
    rw [← mul_assoc, mul_inv_cancel₀ hj₁, one_mul]

/-- Consequently the kernel of evaluated cofactor multiplication has real
dimension four. -/
theorem finrank_ker_linearPairProductEvaluationMap_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    (a : Fin 2 → Form 1) (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ
      (LinearMap.ker (linearPairProductEvaluationMap rho₂ a)) = 4 := by
  let E := linearPairProductEvaluationMap rho₂ a
  have hsurj : Function.Surjective E :=
    linearPairProductEvaluationMap_surjective_of_nonreal
      rho₁ rho₂ hmul hrho₁ hK a haLI
  have hrange : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdomain : Module.finrank ℝ (Fin 2 → Form 1) = 6 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  have hnullity := E.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hK, hdomain] at hnullity
  change Module.finrank ℝ (LinearMap.ker E) = 4
  omega

/-- Restrict the two cofactor-coordinate rows to the scalar hyperplane on
which the complementary cubic cancels. -/
def flat44CommonScalarPairKernelMap
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    LinearMap.ker (flat44CommonScalarCubicCoefficientMap C) →ₗ[ℝ]
      (Fin 2 → Form 1) :=
  (flat44CommonScalarPairCombinationMap C).domRestrict
    (LinearMap.ker (flat44CommonScalarCubicCoefficientMap C))

@[simp] theorem flat44CommonScalarPairKernelMap_apply
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (r : LinearMap.ker (flat44CommonScalarCubicCoefficientMap C)) :
    flat44CommonScalarPairKernelMap C r =
      flat44CommonScalarPairCombinationMap C
        (r : Fin 5 → ℝ) := rfl

/-- The divided hyperplane cannot vanish identically at a compatible
nonreal residue.  The obstruction is the nonzero cofactor Koszul column. -/
theorem exists_flat44CommonDividedQuadratic_evaluation_ne_zero_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    (huLI : LinearIndependent ℝ u)
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    ∃ r : LinearMap.ker
        (flat44CommonScalarCubicCoefficientMap C),
      rho₂ (flat44CommonDividedQuadraticKernelMap C r) ≠ 0 := by
  let P := flat44CommonScalarPairKernelMap C
  let E := linearPairProductEvaluationMap rho₂ D.cofactor
  have hPInj : Function.Injective P := by
    intro r s hrs
    apply flat44CommonDividedQuadraticKernelMap_injective huLI C
    change linearPairProductMap D.cofactor (P r) =
      linearPairProductMap D.cofactor (P s)
    exact congrArg (linearPairProductMap D.cofactor) hrs
  have hPRangeDim : Module.finrank ℝ (LinearMap.range P) = 4 := by
    rw [LinearMap.finrank_range_of_inj hPInj]
    exact finrank_flat44CommonScalarCubicCoefficientKernel C hgcdFree
  have hEKernelDim : Module.finrank ℝ (LinearMap.ker E) = 4 := by
    exact finrank_ker_linearPairProductEvaluationMap_of_nonreal
      rho₁ rho₂ hmul hrho₁ hK D.cofactor
        D.cofactor_linearIndependent
  by_contra hnone
  push Not at hnone
  have hPRangeLe : LinearMap.range P ≤ LinearMap.ker E := by
    rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker]
    simpa [P, E, flat44CommonScalarPairKernelMap,
      linearPairProductEvaluationMap,
      flat44CommonDividedQuadraticKernelMap,
      flat44CommonDividedQuadraticMap] using hnone r
  have hPRangeEq : LinearMap.range P = LinearMap.ker E :=
    Submodule.eq_of_le_of_finrank_eq hPRangeLe
      (hPRangeDim.trans hEKernelDim.symm)
  have hkoszulKer : linearPairKoszul D.cofactor ∈ LinearMap.ker E := by
    rw [LinearMap.mem_ker]
    change rho₂
      (linearPairProductMap D.cofactor
        (linearPairKoszul D.cofactor)) = 0
    rw [LinearMap.mem_ker.mp (linearPairKoszul_mem_ker D.cofactor)]
    exact map_zero rho₂
  have hkoszulRange : linearPairKoszul D.cofactor ∈ LinearMap.range P := by
    rw [hPRangeEq]
    exact hkoszulKer
  obtain ⟨r, hr⟩ := hkoszulRange
  have hdivZero : flat44CommonDividedQuadraticKernelMap C r = 0 := by
    change linearPairProductMap D.cofactor (P r) = 0
    rw [hr]
    exact LinearMap.mem_ker.mp (linearPairKoszul_mem_ker D.cofactor)
  have hrZero : r = 0 :=
    (flat44CommonDividedQuadraticKernelMap_injective huLI C) (by
      simpa using hdivZero)
  have hkoszulNe : linearPairKoszul D.cofactor ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero (0 : Fin 2)
    exact LinearIndependent.ne_zero (1 : Fin 2)
      D.cofactor_linearIndependent (by
        simpa [linearPairKoszul] using hcoord)
  apply hkoszulNe
  rw [← hr, hrZero, map_zero]

end TernarySextic
