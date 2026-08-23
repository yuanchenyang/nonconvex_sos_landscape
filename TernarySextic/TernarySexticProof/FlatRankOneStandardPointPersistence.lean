import TernarySextic.TernarySexticProof.FlatRankOneStandardPointRedundancy

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Point-local persistence for five cubics

The standard-point obstruction has ambient dimension five.  The remaining
finite algebra statement says that retaining all five local generators
through coefficient degree three forces a common linear factor.  Its
contrapositive is exactly the bounded local redundancy needed in the
rank-one branch.
-/

/-- The precise finite persistence theorem left by the rank-one reduction:
if all five generator classes survive in the degree-six fiber at the
standard point, then the cubic subspace has a common linear factor. -/
def HasStandardPointCubicObstructionPersistence : Prop :=
  ∀ q : Fin 5 → Form 3,
    LinearIndependent ℝ q →
    (∀ i, standardPointEvaluation 3 (q i) = 0) →
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3) q)
            standardPointEvaluationVector)) = 5 →
      CubicSubspaceHasCommonLinearFactor
        (Submodule.span ℝ (Set.range q))

/-- Point-local persistence forces a bounded redundancy for every
independent gcd-free five-dimensional cubic family through the point. -/
theorem hasIndependentGcdFreeStandardPointCubicLocalRedundancy_of_obstructionPersistence
    (hpersist : HasStandardPointCubicObstructionPersistence) :
    HasIndependentGcdFreeStandardPointCubicLocalRedundancy := by
  intro q hqLI hqGcd hqZero
  apply localRedundancy_of_exists_standardPointCubicSyzygy q
  rw [← standardPoint_obstruction_range_finrank_le_four_iff q]
  let O := rangeKernelEvaluationObstruction
    (indexedFormMulMap (b := 3) q) standardPointEvaluationVector
  have hle := LinearMap.finrank_range_le O
  have hleFive : Module.finrank ℝ (LinearMap.range O) ≤ 5 := by
    simpa [O, finrank_range_standardPointEvaluationVector_eq_five] using hle
  have hneFive : Module.finrank ℝ (LinearMap.range O) ≠ 5 := by
    intro heq
    exact hqGcd (hpersist q hqLI hqZero (by simpa [O] using heq))
  have hbound : Module.finrank ℝ (LinearMap.range O) ≤ 4 := by
    omega
  simpa [O] using hbound

/-- Hence the finite persistence theorem supplies the exact standard-point
syzygy statement consumed by the rank-one apolar branch. -/
theorem hasIndependentGcdFreeStandardPointCubicSyzygy_of_obstructionPersistence
    (hpersist : HasStandardPointCubicObstructionPersistence) :
    HasIndependentGcdFreeStandardPointCubicSyzygy :=
  hasIndependentGcdFreeStandardPointCubicSyzygy_of_localRedundancy
    (hasIndependentGcdFreeStandardPointCubicLocalRedundancy_of_obstructionPersistence
      hpersist)

end TernarySextic
