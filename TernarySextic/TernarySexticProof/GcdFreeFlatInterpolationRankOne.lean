import TernarySextic.TernarySexticProof.FlatRankOneInterpolationObstruction
import TernarySextic.TernarySexticProof.FlatRankOneStandardPointGrowthContradiction
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The rank-one gcd-free branch, reduced to its sharp local-generator
estimate.  The flat rank-one apolar algebra is the coordinate algebra of one
projective point.  The range of `rangeKernelEvaluationObstruction` is the
space of factor generators that remain minimal at that point.  The proof
blueprint bounds this space by four (in fact by three), which is exactly the
finite-dimensional statement recorded below. -/

/-- The remaining algebraic input in residual rank one: at most four of the
five factor cubics remain independent modulo exact cubic-coefficient
relations vanishing at the residual point. -/
def HasGcdFreeRankOneObstructionRangeBound : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 1 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell),
      Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))
            (flatRhoThreeVector hflat))) ≤ 4

/-- The sharp local-generator estimate supplies the complete rank-one flat
interpolation package. -/
theorem gcdFreeRankFlatInterpolation_one_of_obstructionRangeBound
    (hbound : HasGcdFreeRankOneObstructionRangeBound) :
    HasGcdFreeRankFlatInterpolationTheorem 1 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 1 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  obtain ⟨h2, _h3⟩ :=
    apolar_flat_hilbert_pair_11_of_three_three_eq_one
      (residualFunctional B p u) h3
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_one hrank
  refine ⟨ell, hflat, ?_⟩
  exact
    nonempty_flatSyzygyInterpolationData_of_rankOne_obstruction_range_bound
    hu ell hflat h2
      (hbound B p u hu hsocp.1 hli hgcdFree hrank ell hflat)

/-- Consequently the same local-generator estimate closes the public
residual rank-one resolution branch. -/
theorem gcdFreeRankResolution_one_of_obstructionRangeBound
    (hbound : HasGcdFreeRankOneObstructionRangeBound) :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_one_of_obstructionRangeBound hbound)

/-- The coordinate-free rank-one branch can instead consume the pure finite
standard-point syzygy theorem. -/
theorem gcdFreeRankFlatInterpolation_one_of_standardPointCubicSyzygy
    (hstandard : HasStandardPointCubicSyzygy) :
    HasGcdFreeRankFlatInterpolationTheorem 1 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 1 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  obtain ⟨h2, _h3⟩ :=
    apolar_flat_hilbert_pair_11_of_three_three_eq_one
      (residualFunctional B p u) h3
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_one hrank
  exact ⟨ell, hflat,
    nonempty_flatSyzygyInterpolationData_of_independentGcdFreeStandardPointCubicSyzygy
      (fun q _hli _hgcd hqZero ↦ hstandard q hqZero)
      hu hsocp.1 hli hgcdFree ell hflat h2⟩

theorem gcdFreeRankResolution_one_of_standardPointCubicSyzygy
    (hstandard : HasStandardPointCubicSyzygy) :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_one_of_standardPointCubicSyzygy hstandard)

/-- Final rank-one reduction to the independent gcd-free finite calculation
at the standard point. -/
theorem gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicSyzygy
    (hstandard : HasIndependentGcdFreeStandardPointCubicSyzygy) :
    HasGcdFreeRankFlatInterpolationTheorem 1 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 1 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  obtain ⟨h2, _h3⟩ :=
    apolar_flat_hilbert_pair_11_of_three_three_eq_one
      (residualFunctional B p u) h3
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_one hrank
  exact ⟨ell, hflat,
    nonempty_flatSyzygyInterpolationData_of_independentGcdFreeStandardPointCubicSyzygy
      hstandard hu hsocp.1 hli hgcdFree ell hflat h2⟩

theorem gcdFreeRankResolution_one_of_independentGcdFreeStandardPointCubicSyzygy
    (hstandard : HasIndependentGcdFreeStandardPointCubicSyzygy) :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicSyzygy
      hstandard)

/-- The rank-one branch can be supplied at the still more algebraic
boundary of bounded local redundancy among the five standard-point cubic
generators. -/
theorem gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicLocalRedundancy
    (hlocal : HasIndependentGcdFreeStandardPointCubicLocalRedundancy) :
    HasGcdFreeRankFlatInterpolationTheorem 1 :=
  gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicSyzygy
    (hasIndependentGcdFreeStandardPointCubicSyzygy_of_localRedundancy hlocal)

theorem gcdFreeRankResolution_one_of_independentGcdFreeStandardPointCubicLocalRedundancy
    (hlocal : HasIndependentGcdFreeStandardPointCubicLocalRedundancy) :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicLocalRedundancy
      hlocal)

/-- Final persistence form of the rank-one reduction. -/
theorem gcdFreeRankFlatInterpolation_one_of_standardPointCubicObstructionPersistence
    (hpersist : HasStandardPointCubicObstructionPersistence) :
    HasGcdFreeRankFlatInterpolationTheorem 1 :=
  gcdFreeRankFlatInterpolation_one_of_independentGcdFreeStandardPointCubicSyzygy
    (hasIndependentGcdFreeStandardPointCubicSyzygy_of_obstructionPersistence
      hpersist)

theorem gcdFreeRankResolution_one_of_standardPointCubicObstructionPersistence
    (hpersist : HasStandardPointCubicObstructionPersistence) :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_one_of_standardPointCubicObstructionPersistence
      hpersist)

/-- The residual rank-one flat interpolation branch, with the finite
standard-point growth contradiction discharged unconditionally. -/
theorem gcdFreeRankFlatInterpolation_one :
    HasGcdFreeRankFlatInterpolationTheorem 1 :=
  gcdFreeRankFlatInterpolation_one_of_standardPointCubicObstructionPersistence
    standardPointCubicObstructionPersistence

/-- The unconditional public resolution theorem for residual rank one. -/
theorem gcdFreeRankResolution_one :
    HasGcdFreeRankResolutionTheorem 1 :=
  gcdFreeRankResolution_one_of_standardPointCubicObstructionPersistence
    standardPointCubicObstructionPersistence

end TernarySextic
