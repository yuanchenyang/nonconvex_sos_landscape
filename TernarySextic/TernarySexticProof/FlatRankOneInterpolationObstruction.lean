import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationLinearFiber
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationCore
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The rank-one interpolation obstruction

The remaining rank-one calculation is a finite local-generator bound.  This
file makes that reduction exact.  For a product map `T` and coefficient
evaluation `E`, a quotient of dimension strictly smaller than `range E`
forces an exact syzygy whose evaluation is nonzero.  In the rank-one flat
algebra the evaluation range has dimension five, so it is enough to bound the
displayed obstruction quotient by four. -/

/-- If the target of the kernel-evaluation obstruction has smaller dimension
than the evaluation range, some genuine kernel vector has nonzero
evaluation. -/
theorem exists_ker_with_nonzero_evaluation_of_obstruction_finrank_lt
    {K X Y D : Type*}
    [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hlt : Module.finrank K
        (Y ⧸ (LinearMap.ker E).map T) <
      Module.finrank K (LinearMap.range E)) :
    ∃ x : X, T x = 0 ∧ E x ≠ 0 := by
  let obstruction := rangeKernelEvaluationObstruction T E
  have hker : LinearMap.ker obstruction ≠ ⊥ :=
    obstruction.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨d, hd, hdne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hd' : d ∈ evaluatedKernelRange T E := by
    rw [evaluatedKernelRange_eq_ker_rangeKernelEvaluationObstruction]
    exact hd
  obtain ⟨x, hx, hxd⟩ := hd'
  refine ⟨x, LinearMap.mem_ker.mp hx, ?_⟩
  intro hxzero
  apply hdne
  rw [← hxd]
  apply Subtype.ext
  exact hxzero

/-- The sharp version of the obstruction argument only counts the image of
the obstruction map.  This can be much smaller than its ambient quotient
target; in the rank-one branch it is exactly the local generator space of
the cubic-factor ideal at the residual point. -/
theorem exists_ker_with_nonzero_evaluation_of_obstruction_range_finrank_lt
    {K X Y D : Type*}
    [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hlt : Module.finrank K
        (LinearMap.range (rangeKernelEvaluationObstruction T E)) <
      Module.finrank K (LinearMap.range E)) :
    ∃ x : X, T x = 0 ∧ E x ≠ 0 := by
  let obstruction := rangeKernelEvaluationObstruction T E
  let restricted := obstruction.rangeRestrict
  have hker : LinearMap.ker restricted ≠ ⊥ :=
    restricted.ker_ne_bot_of_finrank_lt (by
      simpa [restricted, obstruction] using hlt)
  obtain ⟨d, hd, hdne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdObstruction : d ∈ LinearMap.ker obstruction := by
    rw [LinearMap.mem_ker] at hd ⊢
    exact congrArg Subtype.val hd
  have hd' : d ∈ evaluatedKernelRange T E := by
    rw [evaluatedKernelRange_eq_ker_rangeKernelEvaluationObstruction]
    exact hdObstruction
  obtain ⟨x, hx, hxd⟩ := hd'
  refine ⟨x, LinearMap.mem_ker.mp hx, ?_⟩
  intro hxzero
  apply hdne
  rw [← hxd]
  apply Subtype.ext
  exact hxzero

/-- Coordinatewise degree-three flat evaluation is onto. -/
theorem flatRhoThreeVector_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatRhoThreeVector hflat) := by
  intro c
  choose f hf using fun i : Fin 5 ↦
    flatRhoThree_surjective hflat (c i)
  refine ⟨f, ?_⟩
  funext i
  exact hf i

/-- The evaluation range has dimension five when the flat operator algebra
has rank one. -/
theorem finrank_range_flatRhoThreeVector_eq_five_of_hilbert_one
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 1) :
    Module.finrank ℝ (LinearMap.range (flatRhoThreeVector hflat)) = 5 := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  have hrange : LinearMap.range (flatRhoThreeVector hflat) = ⊤ :=
    LinearMap.range_eq_top.mpr (flatRhoThreeVector_surjective hflat)
  rw [hrange, finrank_top, Module.finrank_pi_fintype,
    finrank_flatOperatorAlgebra hflat, h2]
  norm_num

/-- A four-dimensional bound on the local obstruction quotient produces one
nonzero exact cubic-syzygy class. -/
theorem exists_nonzero_flatCubicSyzygyClass_of_rankOne_obstruction_bound
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (hbound : Module.finrank ℝ
        (Form 6 ⧸
          (LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))) ≤ 4) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ flatCubicSyzygyClassSpace hflat u hu ∧ c ≠ 0 := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let E := flatRhoThreeVector hflat
  have hErange : Module.finrank ℝ (LinearMap.range E) = 5 :=
    finrank_range_flatRhoThreeVector_eq_five_of_hilbert_one hflat h2
  have hbound' : Module.finrank ℝ
        (Form 6 ⧸ (LinearMap.ker E).map T) ≤ 4 := by
    simpa [T, E] using hbound
  have hlt : Module.finrank ℝ
        (Form 6 ⧸ (LinearMap.ker E).map T) <
      Module.finrank ℝ (LinearMap.range E) := by
    rw [hErange]
    omega
  obtain ⟨f, hfT, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_obstruction_finrank_lt T E hlt
  refine ⟨E f, ?_, hfE⟩
  exact ⟨f, LinearMap.mem_ker.mpr hfT, rfl⟩

/-- A four-dimensional bound on the *range* of the local obstruction is the
sharp hypothesis needed for a nonzero exact rank-one cubic-syzygy class. -/
theorem exists_nonzero_flatCubicSyzygyClass_of_rankOne_obstruction_range_bound
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (hbound : Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))
            (flatRhoThreeVector hflat))) ≤ 4) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ flatCubicSyzygyClassSpace hflat u hu ∧ c ≠ 0 := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let E := flatRhoThreeVector hflat
  have hErange : Module.finrank ℝ (LinearMap.range E) = 5 :=
    finrank_range_flatRhoThreeVector_eq_five_of_hilbert_one hflat h2
  have hbound' : Module.finrank ℝ
      (LinearMap.range (rangeKernelEvaluationObstruction T E)) ≤ 4 := by
    simpa [T, E] using hbound
  have hlt : Module.finrank ℝ
      (LinearMap.range (rangeKernelEvaluationObstruction T E)) <
      Module.finrank ℝ (LinearMap.range E) := by
    rw [hErange]
    omega
  obtain ⟨f, hfT, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_obstruction_range_finrank_lt
      T E hlt
  refine ⟨E f, ?_, hfE⟩
  exact ⟨f, LinearMap.mem_ker.mpr hfT, rfl⟩

/-- Thus the entire rank-one flat interpolation package follows from the
four-dimensional local-generator bound. -/
theorem nonempty_flatSyzygyInterpolationData_of_rankOne_obstruction_bound
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (hbound : Module.finrank ℝ
        (Form 6 ⧸
          (LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))) ≤ 4) :
    Nonempty (FlatSyzygyInterpolationData B p u ell hflat) := by
  obtain ⟨c, hc, hcne⟩ :=
    exists_nonzero_flatCubicSyzygyClass_of_rankOne_obstruction_bound
      hu ell hflat h2 hbound
  exact ⟨flatSyzygyInterpolationData_of_rankOne_nonzeroCubicSyzygyClass
    hu ell hflat h2 c hc hcne⟩

/-- Sharp local-generator form of the rank-one interpolation endpoint. -/
theorem nonempty_flatSyzygyInterpolationData_of_rankOne_obstruction_range_bound
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (hbound : Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))
            (flatRhoThreeVector hflat))) ≤ 4) :
    Nonempty (FlatSyzygyInterpolationData B p u ell hflat) := by
  obtain ⟨c, hc, hcne⟩ :=
    exists_nonzero_flatCubicSyzygyClass_of_rankOne_obstruction_range_bound
      hu ell hflat h2 hbound
  exact ⟨flatSyzygyInterpolationData_of_rankOne_nonzeroCubicSyzygyClass
    hu ell hflat h2 c hc hcne⟩

end TernarySextic
