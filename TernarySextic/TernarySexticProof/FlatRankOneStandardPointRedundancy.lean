import TernarySextic.TernarySexticProof.FlatRankOneStandardPoint
import TernarySextic.TernarySexticProof.FlatRankOneStandardPointInitial

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Bounded local redundancy at the standard point

A local dependence of the five cubic generators consists of a nonzero
constant coefficient vector together with cubic correction coefficients
which vanish at the standard point.  If the resulting two degree-six
products agree, subtracting the corrections gives the exact cubic syzygy
required by the rank-one endpoint. -/

/-- The tagged cubic representing the hidden-coordinate cube.  In the
standard affine chart it is the constant polynomial one. -/
def standardPointUnitCubic : Form 3 := ⟨1, by simp⟩

@[simp] theorem standardPointEvaluation_standardPointUnitCubic :
    standardPointEvaluation 3 standardPointUnitCubic = 1 := by
  simp [standardPointEvaluation, standardPointUnitCubic]

/-- A bounded local redundancy among five cubics: a nonzero scalar
combination, viewed in coefficient degree three by the hidden-coordinate
cube, is equal to a combination with cubic coefficients vanishing at the
standard point. -/
def HasStandardPointCubicLocalRedundancy
    (q : Fin 5 → Form 3) : Prop :=
  ∃ a : Fin 5 → ℝ, a ≠ 0 ∧
    ∃ d : Fin 5 → Form 3,
      standardPointEvaluationVector d = 0 ∧
      indexedFormMulMap q
          (fun i ↦ a i • standardPointUnitCubic) =
        indexedFormMulMap q d

/-- A bounded local redundancy gives an exact cubic-coefficient syzygy
whose coefficient vector has nonzero standard-point evaluation. -/
theorem exists_standardPointCubicSyzygy_of_localRedundancy
    (q : Fin 5 → Form 3)
    (h : HasStandardPointCubicLocalRedundancy q) :
    ∃ c : Fin 5 → Form 3,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVector c ≠ 0 := by
  obtain ⟨a, ha, d, hdEval, hproduct⟩ := h
  let c : Fin 5 → Form 3 :=
    fun i ↦ a i • standardPointUnitCubic - d i
  refine ⟨c, ?_, ?_⟩
  · change indexedFormMulMap q
      ((fun i ↦ a i • standardPointUnitCubic) - d) = 0
    rw [map_sub, hproduct, sub_self]
  · intro hc
    apply ha
    funext i
    have hi := congrFun hc i
    have hd : standardPointEvaluation 3 (d i) = 0 := by
      exact congrFun hdEval i
    change standardPointEvaluation 3 (c i) = 0 at hi
    dsimp only [c] at hi
    rw [map_sub, map_smul,
      standardPointEvaluation_standardPointUnitCubic, hd,
      sub_zero] at hi
    simpa using hi

/-- Conversely, an exact syzygy with nonzero value at the standard point
is a bounded local redundancy: split every coefficient into its value times
the hidden-coordinate cube and a coefficient vanishing at the point. -/
theorem localRedundancy_of_exists_standardPointCubicSyzygy
    (q : Fin 5 → Form 3)
    (h : ∃ c : Fin 5 → Form 3,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVector c ≠ 0) :
    HasStandardPointCubicLocalRedundancy q := by
  obtain ⟨c, hc, hcEval⟩ := h
  let a : Fin 5 → ℝ := fun i ↦ standardPointEvaluation 3 (c i)
  let d : Fin 5 → Form 3 :=
    fun i ↦ a i • standardPointUnitCubic - c i
  refine ⟨a, ?_, d, ?_, ?_⟩
  · intro ha
    apply hcEval
    funext i
    exact congrFun ha i
  · funext i
    change standardPointEvaluation 3 (d i) = 0
    dsimp only [d]
    rw [map_sub, map_smul,
      standardPointEvaluation_standardPointUnitCubic]
    simp [a]
  · change indexedFormMulMap q
        (fun i ↦ a i • standardPointUnitCubic) =
      indexedFormMulMap q
        ((fun i ↦ a i • standardPointUnitCubic) - c)
    rw [map_sub, hc, sub_zero]

theorem localRedundancy_iff_exists_standardPointCubicSyzygy
    (q : Fin 5 → Form 3) :
    HasStandardPointCubicLocalRedundancy q ↔
      ∃ c : Fin 5 → Form 3,
        indexedFormMulMap q c = 0 ∧
          standardPointEvaluationVector c ≠ 0 := by
  exact ⟨exists_standardPointCubicSyzygy_of_localRedundancy q,
    localRedundancy_of_exists_standardPointCubicSyzygy q⟩

/-- Uniform bounded-local-redundancy statement in precisely the independent
gcd-free standard-point scope used by the rank-one assembly. -/
def HasIndependentGcdFreeStandardPointCubicLocalRedundancy : Prop :=
  ∀ q : Fin 5 → Form 3,
    LinearIndependent ℝ q →
    ¬ CubicSubspaceHasCommonLinearFactor
      (Submodule.span ℝ (Set.range q)) →
    (∀ i, standardPointEvaluation 3 (q i) = 0) →
      HasStandardPointCubicLocalRedundancy q

/-- The bounded local redundancy theorem is sufficient for the exact
finite input consumed by the rank-one branch. -/
theorem hasIndependentGcdFreeStandardPointCubicSyzygy_of_localRedundancy
    (hlocal : HasIndependentGcdFreeStandardPointCubicLocalRedundancy) :
    HasIndependentGcdFreeStandardPointCubicSyzygy := by
  intro q hqLI hqGcd hqZero
  exact exists_standardPointCubicSyzygy_of_localRedundancy q
    (hlocal q hqLI hqGcd hqZero)

end TernarySextic
