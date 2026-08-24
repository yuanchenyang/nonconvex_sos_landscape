import TernarySextic.TernarySexticProof.CommonFactorNormalForm
import TernarySextic.TernarySexticProof.CommonFactor44InterpolationEndpoint
import TernarySextic.TernarySexticProof.ArtinianSocleHessian
import TernarySextic.TernarySexticProof.FlatCubicSyzygyGlobalLifting
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankOne
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankTwo
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankThree
import TernarySextic.TernarySexticProof.BinaryFlat22SocleClassification
import TernarySextic.TernarySexticProof.BinaryFlat22SocleProduct
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyDimension
import TernarySextic.TernarySexticProof.BinaryFlat33NonzeroResidueEndpoint
import TernarySextic.TernarySexticProof.BinaryFlat33ReducedRangeFiber
import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCofactorProduct
import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCubicKernelPersistence
import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedPivotCorrection
import TernarySextic.TernarySexticProof.BinaryFlat33SelectedPivotPersistence
import TernarySextic.TernarySexticProof.BinaryFlat33AdaptedPivotGlobalPersistence
import TernarySextic.TernarySexticProof.BinaryFlat33AdaptedUniversalPersistenceProof
import TernarySextic.TernarySexticProof.BinaryFlat33DegreeSixInterpolationCriterion
import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIPersistence
import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalPersistenceClosure
import TernarySextic.TernarySexticProof.EssentialFlat33MinorSyzygies
import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity
import TernarySextic.TernarySexticProof.EssentialFlat33SocleSelectedCubicRestriction
import TernarySextic.TernarySexticProof.EssentialFlat33SocleSelectedKernelSquare
import TernarySextic.TernarySexticProof.EssentialFlat33SelectedObstructionQuotient
import TernarySextic.TernarySexticProof.EssentialFlat33ExistentialLocalObstruction
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticConormalMatrixCriterion
import TernarySextic.TernarySexticProof.EssentialFlat33CubicKernelPersistence
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedUniversalEndpoint
import TernarySextic.TernarySexticProof.EssentialFlat33LocalConormalRelations
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeHonestClass
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeSocleLift
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoMinorLifting
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoSocleClass
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoSocleLift
import TernarySextic.TernarySexticProof.EssentialFlat33RankTwoTransversePersistence
import TernarySextic.TernarySexticProof.EssentialFlat33RankTwoGcdFreeTransversality
import TernarySextic.TernarySexticProof.EssentialFlat33RankTwoFailureNormalFormProof
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneRealResidueCoordinates
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneFactorNormalForm
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankOneLocalCases
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneMixedComponents
import TernarySextic.TernarySexticProof.EssentialFlat33SocleLandingPersistenceProof
import TernarySextic.TernarySexticProof.SelectedDegreeSixPersistenceProof
import TernarySextic.TernarySexticProof.EssentialFlat33GlobalSelectedRegularity
import TernarySextic.TernarySexticProof.EssentialFlat33DegreeSixInterpolationCriterion
import TernarySextic.TernarySexticProof.EssentialFlat33DegreeSixRelationDefect
import TernarySextic.TernarySexticProof.EssentialFlat33SuitableSelectedRegularity
import TernarySextic.TernarySexticProof.EssentialFlat33RangeFiberCriterion
import TernarySextic.TernarySexticProof.EssentialFlat33RealQuadraticRange
import TernarySextic.TernarySexticProof.FiveVectorCodimensionOneNormalForm
import TernarySextic.TernarySexticProof.FlatEssential33Obstruction
import TernarySextic.TernarySexticProof.GcdFreeRankCases
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveAssembly

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- With the common-factor branch unconditional, the public theorem is
reduced exactly to the five possible positive ranks of the independent,
gcd-free middle catalecticant. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_gcdFree_rank_cases
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4)
    (h5 : HasGcdFreeRankResolutionTheorem 5) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_commonFactor_and_rank_cases
    commonFactorResolution h1 h2 h3 h4 h5

/-- The rank-five branch is closed by the flat `(5,5)` interpolation
calculation together with the five-dimensional cubic Gotzmann equality, so
only ranks one through four remain. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_four
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_gcdFree_rank_cases
    h1 h2 h3 h4 gcdFreeRankResolution_five

/-- The common-factor branch and gcd-free ranks four and five are closed,
so the public theorem is reduced exactly to residual ranks one through
three. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_four
    h1 h2 h3 gcdFreeRankResolution_four

/-- The residual rank-one branch is unconditional, so only residual ranks
two and three remain at the public assembly boundary. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    gcdFreeRankResolution_one h2 h3

/-- Residual ranks one and two are unconditional, so the public theorem is
reduced exactly to the residual rank-three branch. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    gcdFreeRankResolution_two h3

/-- Sharp pivot-free rank-three assembly boundary.  The binary chart asks
only for one suitable visible universal socle class, without choosing a
single pivot uniformly across all maximal components.  The essential chart
asks only for one visible honest socle-local relation. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySocleAdaptedUniversalPersistence_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
    (gcdFreeRankResolution_three_of_binarySocleAdaptedUniversalPersistence_and_essentialVisibleGoodLocalRelation
      hbinary hessential)

/-- Canonical-CI version of the sharp rank-three boundary.  Unlike the
older adapted-persistence premise, this asks for the binary local theorem
only for the actual apolar generators returned by the decomposition. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binaryCanonicalPersistence_essentialVisibleGoodLocalRelation
    (hbinary :
      HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP := by
  apply ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
  apply gcdFreeRankResolution_of_flatInterpolation
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_canonicalUniversalPersistence
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · have hessentialSelected :
          HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts :=
        hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
          hessential
      exact
        essentialFlat33_nonzeroUniversalResidues_of_gcdFreeSelectedTheorem
          hessentialSelected hsymm hu hsocp hli hgcdFree hrank h1 h2 h3
            ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

/-- Canonical binary CI persistence paired directly with honest essential
universal residues.  This is the most economical interface for the new
quadratic range-fiber proof of the essential branch. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binaryCanonicalPersistence_essentialNonzeroUniversalResidues
    (hbinary :
      HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues) :
    TernarySexticRankFiveNoSpuriousSOCP := by
  apply ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
  apply gcdFreeRankResolution_of_flatInterpolation
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_canonicalUniversalPersistence
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · exact hessential B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat h2 h3
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

/-- The essential `(3,3)` branch is unconditional by the real/nonreal
quadratic range-fiber argument, leaving only canonical binary CI
persistence in residual rank three. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binaryCanonicalPersistence
    (hbinary :
      HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_binaryCanonicalPersistence_essentialNonzeroUniversalResidues
    hbinary
    gcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues

/-- Literal blueprint-facing form of the sharp rank-three boundary: both
branches choose a suitable local socle relation existentially, and only
that relation's fixed degree-six lifts are required. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySocleAdaptedUniversalPersistence_essentialSuitableSelectedRegularity
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_binarySocleAdaptedUniversalPersistence_essentialVisibleGoodLocalRelation
    hbinary
    (hasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation_of_suitableSelectedGlobalRegularity
      hessential)

/-- Stronger fixed-pivot variant of the preceding rank-three boundary. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySocleAdaptedPivotPersistence_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
    (gcdFreeRankResolution_three_of_binarySocleAdaptedPivotPersistence_and_essentialVisibleGoodLocalRelation
      hbinary hessential)

/-- Sharp current geometric assembly boundary.  For residual ranks two and
three it is enough that every maximal fiber of the honest universal cubic
syzygy module be nonzero.  Hessian strictness, local selector gluing, and all
remaining analytic steps are unconditional. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_nonzeroUniversalResidues
    (h2 : HasGcdFreeRankTwoNonzeroUniversalResidues)
    (h3 : HasGcdFreeRankThreeNonzeroUniversalResidues) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_nonzeroUniversalResidues h2)
    (gcdFreeRankResolution_three_of_nonzeroUniversalResidues h3)

/-- Finite blueprint boundary for the two unresolved ranks.  In residual
rank two (respectively three), the local regularity calculation only has to
restore honest exact cubic syzygies after multiplication by two
(respectively three) fixed flat-algebra basis elements. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_finBasisLocalLifts
    (h2 : HasGcdFreeRankTwoFinBasisLocalLifts)
    (h3 : HasGcdFreeRankThreeFinBasisLocalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_finBasisLocalLifts h2)
    (gcdFreeRankResolution_three_of_finBasisLocalLifts h3)

/-- A lower-degree sufficient boundary: a fifteen-dimensional product of
the five factor cubics with the quadratic apolar kernel closes rank two,
while rank three retains its three basis-multiplier restoration calculation.

This product bound is intentionally not advertised as necessary: the sharp
quadratic dimension identity also leaves a codimension-five exceptional
stratum, which must be handled by the local cubic-syzygy argument. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoQuadraticProduct_and_rankThreeFinBasisLifts
    (h2 : HasGcdFreeRankTwoQuadraticProductFifteen)
    (h3 : HasGcdFreeRankThreeFinBasisLocalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductFifteen h2)
    (gcdFreeRankResolution_three_of_finBasisLocalLifts h3)

/-- Sharper relative version of the preceding sufficient boundary.  Rank
two closes whenever multiplying by arbitrary quadrics adds at most four
dimensions beyond multiplication by the quadratic apolar kernel. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoQuadraticCodimension_and_rankThreeFinBasisLifts
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFour)
    (h3 : HasGcdFreeRankThreeFinBasisLocalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFour h2)
    (gcdFreeRankResolution_three_of_finBasisLocalLifts h3)

/-- Lower-degree relative boundary on both unresolved ranks: rank two uses
the quadratic product codimension, while rank three uses honest global
linear syzygies and bounds those invisible in each maximal residue. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoQuadraticCodimension_and_rankThreeLinearResidues
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFour)
    (h3 : HasGcdFreeRankThreeLinearSyzygyResidueBound) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFour h2)
    (gcdFreeRankResolution_three_of_linearSyzygyResidueBound h3)

/-- Branch-sensitive rank-three boundary paired with the sharp rank-two
quadratic codimension estimate.  The essential `(3,3)` branch uses the
pointwise quadratic range-loss theorem.  The binary branch temporarily
retains the older saturated-minor hypothesis; the obstruction theorem shows
that hypothesis is too strong to serve as the final unconditional route. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_quadraticRangeBounds
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFour)
    (h3binary : HasGcdFreeRankThreeBinarySaturatedMinors)
    (h3essential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFour h2)
    (gcdFreeRankResolution_three_of_saturatedMinors_and_quadraticRangeLossFour
      h3binary h3essential)

/-- Pointwise version of the lower-degree assembly boundary.  Rank two is
reduced directly to loss of at most four product directions at each maximal
component, which also covers the global codimension-five stratum whenever
the required local cofactor relation is visible. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoQuadraticRangeLoss_and_rankThreeFinBasisLifts
    (h2 : HasGcdFreeRankTwoQuadraticRangeLossFour)
    (h3 : HasGcdFreeRankThreeFinBasisLocalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticRangeLossFour h2)
    (gcdFreeRankResolution_three_of_finBasisLocalLifts h3)

/-- Exact current rank-two local boundary: a global product codimension of
at most five is enough once every maximal component contributes one product
direction beyond the globally invisible quadratic product. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLocalGainOne_and_rankThreeFinBasisLifts
    (h2 : HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne)
    (h3 : HasGcdFreeRankThreeFinBasisLocalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveLocalGainOne h2)
    (gcdFreeRankResolution_three_of_finBasisLocalLifts h3)

/-- Sharpest current branchwise assembly boundary.  Rank two asks for one
locally visible quadratic product direction.  Binary rank three asks for
honest realization only on the principal kernel pieces used by the socle
and idempotent arguments, while essential rank three asks for the pointwise
quadratic range-loss-four estimate. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_local_product_and_principal_kernel_bounds
    (h2 : HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (h3essential : HasGcdFreeRankThreeEssentialQuadraticRangeLossFour) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveLocalGainOne h2)
    (gcdFreeRankResolution_three_of_principalKernel_and_quadraticRangeLossFour
      h3binary h3essential)

/-- Blueprint-shaped form of the sharp current boundary.  The essential
rank-three hypothesis asks directly for the fixed-degree lift of the local
conormal relation constructed from the augmented Hilbert--Burch rows. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_localGain_principalKernel_conormalLifts
    (h2 : HasGcdFreeRankTwoQuadraticCodimFiveLocalGainOne)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (h3essential : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveLocalGainOne h2)
    (gcdFreeRankResolution_three_of_principalKernel_and_quadraticConormalLifts
      h3binary h3essential)

/-- Sharpest current branchwise boundary.  In rank two the one-direction
local gain is needed only at real maximal components; nonreal components are
automatic because their residue field already has real dimension two. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_realLocalGain_principalKernel_conormalLifts
    (h2 : HasGcdFreeRankTwoQuadraticCodimFiveRealLocalGainOne)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (h3essential : HasGcdFreeRankThreeEssentialQuadraticConormalLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveRealLocalGainOne h2)
    (gcdFreeRankResolution_three_of_principalKernel_and_quadraticConormalLifts
      h3binary h3essential)

/-- Weakened lower-degree branchwise boundary.  Rank two retains only the
global quadratic-product codimension-five estimate, while the essential
rank-three branch asks for one lifted nonzero quadratic conormal relation
per maximal component. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoProductCodimFive_principalKernel_oneConormalLift
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalKernelRealization)
    (h3essential : HasGcdFreeRankThreeEssentialOneQuadraticConormalLift) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_principalKernel_and_oneQuadraticConormalLift
      h3binary h3essential)

/-- Sharpest current blueprint boundary.  In rank two the nonreal and dual
components are unconditional; only complementary-idempotent cofactor-kernel
lifting remains on a split real component.  In rank three, the binary branch
asks for exact-minor generation only on the principal families actually used
by the proof, and the essential branch asks for the fixed degree-two
augmented-row correction. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_complementKernel_principalMinorGeneration_augmentedRowCorrection
    (h2 :
      HasGcdFreeRankTwoQuadraticCodimFiveComplementKernelRealization)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCorrection) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveComplementKernel h2)
    (gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCorrection
      h3binary h3essential)

/-- Fully finite-dimensional form of the current blueprint boundary.  The
rank-two branch retains only complementary-idempotent exact lifting on split
real components; the binary rank-three branch retains principal exact-minor
generation; and the essential rank-three branch is the equality of the
invisible augmented-row image with the corresponding range intersection. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_complementKernel_principalMinorGeneration_augmentedRowCokernelVanishing
    (h2 :
      HasGcdFreeRankTwoQuadraticCodimFiveComplementKernelRealization)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveComplementKernel h2)
    (gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCokernelVanishing
      h3binary h3essential)

/-- Coordinate-algebra form of the three remaining fixed-degree inputs.  In
rank two, the split chart now needs only the mod-linear-factor cancellation
which forces cofactor stability; its ensuing Koszul contradiction and
gcd-free conclusion are unconditional. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_splitCofactorStability_principalMinorGeneration_augmentedRowCokernelVanishing
    (h2 :
      HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts)
    (h3binary : HasGcdFreeRankThreeBinaryPrincipalMinorGeneration)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveSplitCofactorStabilityCharts
      h2)
    (gcdFreeRankResolution_three_of_principalMinorGeneration_and_augmentedQuadraticRowCokernelVanishing
      h3binary h3essential)

/-- Smallest current all-numerical assembly boundary.  Rank two is reduced
to normalized split-chart cancellation.  Each rank-three branch is reduced
to vanishing of one explicitly displayed finite-dimensional cokernel: the
degree-five scalar-pivot correction in the binary branch and the augmented
quadratic-row correction in the essential branch. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_splitCofactorStability_and_rankThreeCokernelVanishing
    (h2 :
      HasGcdFreeRankTwoQuadraticCodimFiveSplitCofactorStabilityCharts)
    (h3binary :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveSplitCofactorStabilityCharts
      h2)
    (gcdFreeRankResolution_three_of_pivotQuadraticCorrectionCokernelVanishing_and_augmentedQuadraticRowCokernelVanishing
      h3binary h3essential)

/-- Normalized-chart form of the finite algebraic boundary. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_normalizedSplitCI_and_rankThreeCokernelVanishing
    (h2 : HasGcdFreeRankTwoQuadraticCodimFiveNormalizedSplitCICharts)
    (h3binary :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticCodimFiveNormalizedSplitCICharts h2)
    (gcdFreeRankResolution_three_of_pivotQuadraticCorrectionCokernelVanishing_and_augmentedQuadraticRowCokernelVanishing
      h3binary h3essential)

/-- Sharpest current finite algebraic boundary.  The reduced-real split
charts and their visible-product gain are unconditional in flat `(2,2)`, so
rank two retains only the global quadratic-product codimension-five estimate.
Both rank-three branches retain the vanishing of an explicit kernel-image
defect. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoQuadraticProductCodimensionFive_and_rankThreeCokernelVanishing
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinaryPivotQuadraticCorrectionCokernelVanishing)
    (h3essential :
      HasGcdFreeRankThreeEssentialAugmentedQuadraticRowCokernelVanishing) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_pivotQuadraticCorrectionCokernelVanishing_and_augmentedQuadraticRowCokernelVanishing
      h3binary h3essential)

/-- Optional lower-degree assembly boundary.  Rank two retains the global
quadratic-product codimension-five estimate.  Binary rank three assumes a
pivot Tor-generation statement which can fail in general, and essential
rank three asks for one lifted local conormal relation per maximal
component. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoProductCodimFive_pivotExactGeneration_oneConormalLift
    (h2 : HasGcdFreeRankTwoQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryPivotExactRelationGeneration)
    (h3essential :
      HasGcdFreeRankThreeEssentialOneQuadraticConormalLift) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_quadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_pivotExactRelationGeneration_and_oneConormalLift
      h3binary h3essential)

/-- Optional mixed-degree sufficient boundary.  The binary pivot condition
is stronger than the cubic local-lifting statement used in the blueprint
and is not expected to hold unconditionally; this theorem is retained only
as a valid implication for presentations where that extra condition can be
verified. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_conormalBudget_pivotExactGeneration_oneLocalCubicLifts
    (h2 :
      HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive)
    (h3binary : HasGcdFreeRankThreeBinaryPivotExactRelationGeneration)
    (h3essential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_kernelProductConormalSaturationBudgetFive h2)
    (gcdFreeRankResolution_three_of_pivotExactRelationGeneration_and_oneLocalCubicFinBasisLifts
      h3binary h3essential)

/-- Blueprint-faithful current assembly boundary.  Rank two is the exact
coupled conormal/saturation budget after the fixed conormal-four term.  Both
rank-three Hilbert branches use precisely one visible local cubic relation
and its three canonical flat-algebra basis multiples, matching the
fixed-degree content of Lemma 3.2. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_conormalBudget_branchwiseOneLocalCubicFinBasisLifts
    (h2 :
      HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_kernelProductConormalSaturationBudgetFive h2)
    (gcdFreeRankResolution_three_of_branchwiseOneLocalCubicFinBasisLifts
      h3binary h3essential)

/-- Refined blueprint boundary.  The binary rank-three Hilbert branch keeps
its cubic local-lift statement, while the essential `(3,3)` branch is reduced
to the single fixed-degree restriction-surjectivity theorem; its local lifts
follow internally from SOCP nilradical elimination and Artinian splitting. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_conormalBudget_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
    (h2 :
      HasGcdFreeRankTwoQuadraticKernelProductConormalSaturationBudgetFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_kernelProductConormalSaturationBudgetFive h2)
    (gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
      h3binary h3essential)

/-- Sharpest current blueprint-faithful assembly boundary.  The rank-two
product calculation is required only in the two low-shadow cases ten and
eleven; the shadow-at-least-twelve branch is proved.  Rank three retains the
one-local cubic fixed-basis lifting statement on both Hilbert branches. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_branchwiseOneLocalCubicFinBasisLifts
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialOneLocalCubicFinBasisLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_branchwiseOneLocalCubicFinBasisLifts
      h3binary h3essential)

/-- A stronger diagnostic boundary.  Rank two remains only in the two
low-shadow profiles.  The essential rank-three assumption lifts every
augmented conormal relation, which is stronger than the socle-selected
restriction statement actually used in blueprint Lemma 3.2. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialRestrictionSurjectivity
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
      h3binary h3essential)

/-- Sharp blueprint-faithful assembly boundary for the essential branch.
Only one visible local relation at each maximal component is lifted after
socle localization, together with its three fixed flat-basis multiples. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialSocleSelectedLifts
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialSocleSelectedLifts
      h3binary h3essential)

/-- Equivalent selected-saturation assembly boundary.  Hilbert--Burch
exactness automatically lands the three chosen sections in `K²`; the only
essential hypothesis is their constrained upgrade into `L K`. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialSelectedKernelSquareUpgrade
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialSocleSelectedLifts
    h2 h3binary
    (hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_selectedKernelSquareUpgrade
      h3essential)

/-- Blueprint-faithful selected assembly boundary on both rank-three
Hilbert branches.  The binary hypothesis retains one fixed visible
complete-intersection cofactor relation and its three basis multiples; the
essential hypothesis retains the three fixed socle-selected sections whose
Hilbert--Burch lifts land in `K²`. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySelectedCofactorProduct_essentialSelectedKernelSquareUpgrade
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinarySelectedSplitCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialSelectedKernelSquareUpgrade
    h2
    (hasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts_of_selectedSplitCofactorProductUpgrade
      h3binary)
    h3essential

/-- Sharp split-free selected boundary on both rank-three Hilbert branches.
In the binary branch the fixed visible cofactor relation is first multiplied
by a maximal-ideal socle element.  Its selected cubic lifts and SOCP Hessian
strictness eliminate the nilradical, so direct-factor splitting is a
conclusion rather than a regularity hypothesis. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialSelectedKernelSquareUpgrade
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialSelectedKernelSquareUpgrade
      h3binary h3essential)

/-- Rank three reduced to the two honest fixed-degree regularity statements.
The rank-two input is unconditional.  On the essential chart the hypothesis
is the inclusion of the three prescribed socle targets in the restriction
image of exact cubic syzygies. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySocleSelectedProduct_essentialGlobalSelectedRegularity
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialGlobalSelectedRegularity) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialSelectedKernelSquareUpgrade
    hasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive
    hbinary
    (hasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel_of_globalSelectedRegularity
      hessential)

/-- Finite-dimensional form of the sharp split-free selected boundary.  In
the essential branch the remaining hypothesis is exactly that the span of
the three intrinsic classes in `S₆ / (L K₃)` has finrank zero; its finrank
is unconditionally at most three. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialSelectedObstructionFinrankZero
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialSelectedObstructionFinrankZero) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialSelectedKernelSquareUpgrade
    h2 h3binary
    (hasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel_of_obstructionFinrankZero
      h3essential)

/-- Clean existential essential boundary: the good local relation kernel is
not contained in the invisible factor-coordinate subspace. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialVisibleGoodLocalRelation
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
      h3binary h3essential)

/-- After the unconditional socle normal-form persistence theorem, the
rank-two side of the clean existential assembly boundary retains only the
sharp maximal fixed-block overlap case. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoMaximalOverlap_binarySocleSelectedProduct_essentialVisibleGoodLocalRelation
    (h2 : HasFlat22ShadowElevenMaximalOverlapPersistence)
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_maximalOverlapPersistence h2)
    (gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
      h3binary h3essential)

/-- Residual rank two is now unconditional.  The public theorem therefore
retains only the two genuinely rank-three local regularity inputs. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySocleSelectedProduct_essentialVisibleGoodLocalRelation
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    gcdFreeRankResolution_two
    (gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
      h3binary h3essential)

/-- Refined binary rank-three assembly boundary.  The binary branch now asks
only for correction of the three socle-selected scalar-pivot classes used by
the proof; it no longer assumes a global linear-syzygy residue or full
quadratic-kernel persistence statement. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binarySelectedPivotCorrection_essentialVisibleGoodLocalRelation
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedPivotCorrection)
    (h3essential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_binarySocleSelectedProduct_essentialVisibleGoodLocalRelation
    (hasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade_of_pivotCorrection
      h3binary)
    h3essential

/-- Clean Assembly-facing residue boundary after the unconditional rank-two
theorem.  In the binary Hilbert branch it asks only that the honest global
linear-syzygy kernel have nonzero image at every maximal residue; no
alignment with an arbitrarily selected cofactor relation is required.  The
essential branch retains the existing visible-good local relation premise. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_binaryNonzeroLinearSyzygyResidues_essentialVisibleGoodLocalRelation
    (h3binary :
      ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
      ∀ (hu : IsAdmissiblePoint u),
      IsFOCP B p u →
      LinearIndependent ℝ u →
      ¬ FactorCubicsHaveCommonLinearFactor u →
      Module.finrank ℝ
          (LinearMap.range (catalecticantMap B p u)) = 3 →
      apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
      ∀ (ell : Form 1)
        (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
        (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
        (m : MaximalSpectrum (FlatOperatorAlgebra hflat)),
        ∃ s : LinearMap.ker (factorLinearSyzygyMap u hu),
          maximalResidueVector m
            (flatRhoOneVector hflat (s : Fin 5 → Form 1)) ≠ 0)
    (h3essential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_case_three
    (gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialSocleSelectedLifts
      (hasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts_of_nonzero_linearSyzygyResidues
        h3binary)
      (hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
        h3essential))

/-- Alternative lower-degree essential boundary.  Instead of the large
augmented-row cokernel, it asks only that the exact quadratic augmented
kernel have a nonzero image in its five factor residue coordinates at each
maximal component. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binarySocleSelectedProduct_essentialQuadraticFactorResidueRankPositive
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (h3essential :
      HasGcdFreeRankThreeEssentialQuadraticConormalFactorResidueRankPositive) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_two_three
    (gcdFreeRankResolution_two_of_lowShadowQuadraticProductCodimensionFive h2)
    (gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialQuadraticFactorResidueRankPositive
      h3binary h3essential)

/-- A clean, stronger finite-dimensional sufficient boundary: the essential
rank-three regularity input follows from the equality `L K₃ = L S₃` inside
ternary sextics.  The socle-selected fixed-basis lifting statement is the
sharper blueprint-faithful boundary recorded above. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialCubicKernelPersistence
    (h2 : HasGcdFreeRankTwoLowShadowQuadraticProductCodimensionFive)
    (h3binary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (h3essential :
      HasGcdFreeRankThreeEssentialCubicKernelPersistence) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rankTwoLowShadow_binaryCubicLift_essentialRestrictionSurjectivity
    h2 h3binary
    (hasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity_of_cubicKernelPersistence
      h3essential)

/-- After the rank-one local-generator estimate, only residual ranks two
and three remain at the public assembly boundary. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rankOneObstructionRangeBound_and_rank_cases_two_three
    (hbound : HasGcdFreeRankOneObstructionRangeBound)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (gcdFreeRankResolution_one_of_obstructionRangeBound hbound) h2 h3

/-- Equivalently, after the pure standard-point cubic-syzygy calculation,
only residual ranks two and three remain. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_standardPointCubicSyzygy_and_rank_cases_two_three
    (hstandard : HasStandardPointCubicSyzygy)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (gcdFreeRankResolution_one_of_standardPointCubicSyzygy hstandard) h2 h3

/-- Sharp rank-one assembly boundary: the only rank-one input is the finite
independent gcd-free standard-point syzygy theorem. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_independentGcdFreeStandardPointCubicSyzygy_and_rank_cases_two_three
    (hstandard : HasIndependentGcdFreeStandardPointCubicSyzygy)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (gcdFreeRankResolution_one_of_independentGcdFreeStandardPointCubicSyzygy
      hstandard) h2 h3

/-- Algebraic rank-one assembly boundary: it is enough to prove that one
of the five standard-point cubic generators is redundant using cubic
coefficients vanishing at that point. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_independentGcdFreeStandardPointCubicLocalRedundancy_and_rank_cases_two_three
    (hlocal : HasIndependentGcdFreeStandardPointCubicLocalRedundancy)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (gcdFreeRankResolution_one_of_independentGcdFreeStandardPointCubicLocalRedundancy
      hlocal) h2 h3

/-- Minimal rank-one assembly boundary: full five-dimensional persistence
of the point-local obstruction must force a common linear factor. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_standardPointCubicObstructionPersistence_and_rank_cases_two_three
    (hpersist : HasStandardPointCubicObstructionPersistence)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_three
    (gcdFreeRankResolution_one_of_standardPointCubicObstructionPersistence
      hpersist) h2 h3

end TernarySextic
