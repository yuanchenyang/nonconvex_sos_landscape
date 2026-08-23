import TernarySextic.TernarySexticProof.BinaryFlat22SocleClassification
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! # A product-dimension criterion for the flat `(2,2)` socle lift

In a two-dimensional flat algebra, a nonzero scalar `sigma` spans a
five-dimensional subspace of coefficient vectors `sigma * ℝ^5`.  Thus an
honest cubic-syzygy class space of dimension at least six must contain a
nonzero vector divisible by `sigma`.  This supplies exactly the local lift
needed to exclude the square-zero maximal-ideal branch.

The second half of the file bounds the codimension of the honest class space
by the degree-six obstruction.  Consequently the concrete product estimate
`dim (L · ker rho₃) ≥ 24` implies all square-zero socle lifts. -/

/-- Coordinatewise real scalar multiplication by one algebra element. -/
def scalarSocleVectorMap
    {R : Type*} [AddCommGroup R] [Module ℝ R]
    (sigma : R) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → R) where
  toFun c i := c i • sigma
  map_add' := by
    intro c d
    funext i
    exact add_smul (c i) (d i) sigma
  map_smul' := by
    intro r c
    funext i
    exact mul_smul r (c i) sigma

/-- A nonzero common algebra factor gives an injective five-dimensional
family of coefficient vectors. -/
theorem scalarSocleVectorMap_injective
    {R : Type*} [AddCommGroup R] [Module ℝ R]
    {sigma : R} (hsigma : sigma ≠ 0) :
    Function.Injective (scalarSocleVectorMap sigma) := by
  intro c d hcd
  funext i
  exact smul_left_injective ℝ hsigma (congrFun hcd i)

/-- The scalar-socle coefficient family has real dimension five. -/
theorem finrank_range_scalarSocleVectorMap_eq_five
    {R : Type*} [AddCommGroup R] [Module ℝ R]
    [FiniteDimensional ℝ R]
    {sigma : R} (hsigma : sigma ≠ 0) :
    Module.finrank ℝ (LinearMap.range (scalarSocleVectorMap sigma)) = 5 := by
  rw [LinearMap.finrank_range_of_inj
    (scalarSocleVectorMap_injective hsigma)]
  simp

/-- The prescribed scalar-socle family, regarded inside the (surjective)
flat coefficient-evaluation range. -/
def scalarSocleEvaluationRangeMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (sigma : FlatOperatorAlgebra hflat) :
    (Fin 5 → ℝ) →ₗ[ℝ] LinearMap.range (flatRhoThreeVector hflat) :=
  (scalarSocleVectorMap sigma).codRestrict
    (LinearMap.range (flatRhoThreeVector hflat)) (by
      intro c
      exact LinearMap.mem_range.mpr
        ((flatRhoThreeVector_surjective hflat)
          (scalarSocleVectorMap sigma c)))

/-- If the degree-six obstruction has rank at most four on the prescribed
five-dimensional family `sigma * ℝ^5`, then `sigma` supports a nonzero honest
exact cubic syzygy class. -/
theorem exists_nonzero_leftMulVector_mem_of_restricted_obstruction_range_le_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (sigma : FlatOperatorAlgebra hflat) (hsigma : sigma ≠ 0)
    (hbound : Module.finrank ℝ
      (LinearMap.range
        ((rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 3)
            (admissiblePointCubics u hu))
          (flatRhoThreeVector hflat)).comp
            (scalarSocleEvaluationRangeMap hflat sigma))) ≤ 4) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector sigma c ≠ 0 ∧
        leftMulVector sigma c ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let S := scalarSocleEvaluationRangeMap hflat sigma
  let O := rangeKernelEvaluationObstruction T (flatRhoThreeVector hflat)
  let F := O.comp S
  have hbound' : Module.finrank ℝ (LinearMap.range F) ≤ 4 := by
    simpa [F, O, S, T] using hbound
  have hdom : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by simp
  have hnull := F.finrank_range_add_finrank_ker
  have hkerPos : 0 < Module.finrank ℝ (LinearMap.ker F) := by
    rw [hdom] at hnull
    omega
  have hkerNe : LinearMap.ker F ≠ ⊥ := by
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerPos
    apply (Submodule.ne_bot_iff _).2
    refine ⟨x.1, x.2, ?_⟩
    intro hzero
    exact hx (Subtype.ext hzero)
  obtain ⟨c, hcKer, hcNe⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hkerNe
  have hscalarNe : scalarSocleVectorMap sigma (c : Fin 5 → ℝ) ≠ 0 := by
    intro hzero
    apply hcNe
    apply scalarSocleVectorMap_injective hsigma
    have hmapZero : scalarSocleVectorMap sigma (0 : Fin 5 → ℝ) = 0 := by
      funext i
      change (0 : ℝ) • sigma = 0
      exact zero_smul ℝ sigma
    exact hzero.trans hmapZero.symm
  have hFzero : O (S (c : Fin 5 → ℝ)) = 0 := by
    have := LinearMap.mem_ker.mp hcKer
    simpa [F] using this
  have hSeval : S (c : Fin 5 → ℝ) ∈
      evaluatedKernelRange T (flatRhoThreeVector hflat) := by
    rw [evaluatedKernelRange_eq_ker_rangeKernelEvaluationObstruction]
    change O (S (c : Fin 5 → ℝ)) = 0
    exact hFzero
  obtain ⟨f, hfT, hfS⟩ := hSeval
  have hEvalScalar : flatRhoThreeVector hflat f =
      scalarSocleVectorMap sigma (c : Fin 5 → ℝ) := by
    exact congrArg Subtype.val hfS
  let cR : Fin 5 → FlatOperatorAlgebra hflat :=
    fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (c i)
  have hleftScalar : leftMulVector sigma cR =
      scalarSocleVectorMap sigma (c : Fin 5 → ℝ) := by
    funext i
    change sigma * algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) =
      c i • sigma
    rw [mul_comm]
    exact (Algebra.smul_def (c i) sigma).symm
  refine ⟨cR, ?_, ?_⟩
  · rw [hleftScalar]
    exact hscalarNe
  · refine ⟨f, hfT, ?_⟩
    exact hEvalScalar.trans hleftScalar.symm

/-- The ambient obstruction-quotient bound implies the sharp restricted
bound for every prescribed scalar factor. -/
theorem exists_nonzero_leftMulVector_mem_of_obstruction_quotient_le_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (sigma : FlatOperatorAlgebra hflat) (hsigma : sigma ≠ 0)
    (hbound : Module.finrank ℝ
      (Form 6 ⧸
        (LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3)
            (admissiblePointCubics u hu))) ≤ 4) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector sigma c ≠ 0 ∧
        leftMulVector sigma c ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  apply
    exists_nonzero_leftMulVector_mem_of_restricted_obstruction_range_le_four
      hu ell hflat sigma hsigma
  exact (LinearMap.range
    ((rangeKernelEvaluationObstruction
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))
      (flatRhoThreeVector hflat)).comp
        (scalarSocleEvaluationRangeMap hflat sigma))).finrank_le.trans hbound

/-- A four-dimensional degree-six obstruction quotient supplies all
square-zero maximal-ideal socle lifts. -/
theorem hasSquareZeroMaximalFlatCubicSocleExactLifts_of_obstruction_quotient_le_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hbound : Module.finrank ℝ
      (Form 6 ⧸
        (LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3)
            (admissiblePointCubics u hu))) ≤ 4) :
    HasSquareZeroMaximalFlatCubicSocleExactLifts hu ell hflat := by
  intro _m _hmSq sigma hsigma _hsigmaM _hsigmaSocle
  exact
    exists_nonzero_leftMulVector_mem_of_obstruction_quotient_le_four
      hu ell hflat sigma hsigma hbound

/-- A twenty-four-dimensional product by the cubic flat kernel forces the
ambient obstruction quotient to have dimension at most four. -/
theorem obstruction_quotient_finrank_le_four_of_flat22_product_ge_twentyFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hproduct : 24 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    Module.finrank ℝ
      (Form 6 ⧸
        (LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3)
            (admissiblePointCubics u hu))) ≤ 4 := by
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let E := flatRhoThreeVector hflat
  have hquot : Module.finrank ℝ
      (Form 6 ⧸ (LinearMap.ker E).map T) ≤ 4 := by
    have hmap : (LinearMap.ker E).map T =
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat)) := by
      simpa [T, E] using map_rankOneCoefficientKernel_eq_product
        hflat u hu
    rw [hmap]
    change Module.finrank ℝ
      (Form (3 + 3) ⧸
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat))) ≤ 4
    have hdim :=
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))).finrank_quotient_add_finrank
    rw [finrank_form_six] at hdim
    omega
  simpa [T, E] using hquot

/-- The concrete degree-six product estimate supplies all square-zero socle
lifts in residual Hilbert pair `(2,2)`. -/
theorem hasSquareZeroMaximalFlatCubicSocleExactLifts_of_product_ge_twentyFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hproduct : 24 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    HasSquareZeroMaximalFlatCubicSocleExactLifts hu ell hflat := by
  apply
    hasSquareZeroMaximalFlatCubicSocleExactLifts_of_obstruction_quotient_le_four
      hu ell hflat
  exact obstruction_quotient_finrank_le_four_of_flat22_product_ge_twentyFour
    hu ell hflat hproduct

/-- Under the same concrete product estimate, Hessian strictness eliminates
the local square-zero algebra and every maximal ideal of the flat `(2,2)`
algebra is a direct-factor ideal. -/
theorem hasIdempotentGeneratedMaximalIdeals_flat22_of_product_ge_twentyFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hproduct : 24 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat) := by
  apply hasIdempotentGeneratedMaximalIdeals_flat22_of_socleExactLifts
    hB hu hsocp ell hflat h2
  exact hasSquareZeroMaximalFlatCubicSocleExactLifts_of_product_ge_twentyFour
    hu ell hflat hproduct

end TernarySextic
