import TernarySextic.TernarySexticProof.EssentialFlat33ExistentialLocalObstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The suitable, rather than arbitrary, selected local relation

Blueprint Lemma 3.2 chooses a local conormal relation which belongs to the
restriction of the syzygy bundle.  It does not assert that an arbitrary
visible relation in the larger augmented conormal kernel has this property.

This file gives the exact fixed-degree formulation.  The relation `z` is an
existential witness, and its three flat-basis multiples are required to lie
in the image of honest cubic-coefficient syzygies.  We prove that this is
equivalent to the previously isolated noncontainment of the good local
kernel in the invisible subspace.  Thus no arbitrary `Classical.choose`
witness is hidden in the global regularity obligation.
-/

/-- The three coefficient vectors selected from a specified augmented local
relation, rather than from an arbitrary globally fixed choice. -/
def essentialFlat33SuitableSelectedFlatTargetSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (z : Fin 7 → FlatOperatorAlgebra hflat)
    (sigma : FlatOperatorAlgebra hflat) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  Submodule.span ℝ (Set.range fun j : Fin 3 ↦ fun i : Fin 5 ↦
    flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
      essentialFlat33AugmentedFactorPart (sigma • z) i)

/-- For a specified relation, inclusion of the three selected targets is
equivalent to universal honest realizability of its socle-localized factor
part. -/
theorem essentialFlat33_suitableTargetSpace_le_classSpace_iff_universal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (z : Fin 7 → FlatOperatorAlgebra hflat)
    (sigma : FlatOperatorAlgebra hflat) :
    essentialFlat33SuitableSelectedFlatTargetSpace hflat h2 z sigma ≤
        flatCubicSyzygyClassSpace hflat u hu ↔
      essentialFlat33AugmentedFactorPart (sigma • z) ∈
        universalFlatCubicSyzygySubmodule hflat u hu := by
  constructor
  · intro htarget
    apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
      hu ell hflat
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
      (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
    intro j
    apply htarget
    unfold essentialFlat33SuitableSelectedFlatTargetSpace
    exact Submodule.subset_span (Set.mem_range_self j)
  · intro huniv
    unfold essentialFlat33SuitableSelectedFlatTargetSpace
    rw [Submodule.span_le]
    intro d hd
    obtain ⟨j, rfl⟩ := hd
    exact huniv (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)

/-- Pointwise blueprint-faithful regularity: choose some visible augmented
local relation, and lift precisely its three socle-localized basis
multiples. -/
def HasEssentialFlat33SuitableSelectedGlobalRegularityAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ z : Fin 7 → FlatOperatorAlgebra hflat,
    z ∈ essentialFlat33LocalAugmentedRelationSpace hflat a s m ∧
    maximalResidueVector m (essentialFlat33AugmentedFactorPart z) ≠ 0 ∧
    essentialFlat33SuitableSelectedFlatTargetSpace hflat h2 z sigma ≤
      flatCubicSyzygyClassSpace hflat u hu

/-- The suitable selected formulation is exactly the assertion that the
good local kernel contains a visible vector. -/
theorem essentialFlat33_suitableSelectedGlobalRegularityAt_iff_good_not_le_invisible
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    HasEssentialFlat33SuitableSelectedGlobalRegularityAt
        hu ell hflat h2 a s m sigma ↔
      ¬ essentialFlat33GoodSocleLocalRelationSpace
          hu ell hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  constructor
  · rintro ⟨z, hzLocal, hzVisible, hzTarget⟩ hle
    let zLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
      ⟨z, hzLocal⟩
    have hzUniversal : essentialFlat33AugmentedFactorPart (sigma • z) ∈
        universalFlatCubicSyzygySubmodule hflat u hu :=
      (essentialFlat33_suitableTargetSpace_le_classSpace_iff_universal
        hu ell hflat h2 z sigma).mp hzTarget
    have hzGood : zLocal ∈ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma := by
      apply LinearMap.mem_ker.mpr
      apply
        (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
          hu ell hflat h2
          (essentialFlat33AugmentedFactorPart (sigma • z))).mpr
      exact hzUniversal
    have hzInvisible := hle hzGood
    apply hzVisible
    exact (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m z).mp hzInvisible |>.2
  · intro hnot
    obtain ⟨z, hzGood, hzNotInvisible⟩ :=
      SetLike.not_le_iff_exists.mp hnot
    refine ⟨z.1, z.2, ?_, ?_⟩
    · intro hzResidue
      apply hzNotInvisible
      exact (mem_invisibleLocalAugmentedRelationSpace_iff
        hflat a s m z.1).mpr ⟨z.2, hzResidue⟩
    · apply
        (essentialFlat33_suitableTargetSpace_le_classSpace_iff_universal
          hu ell hflat h2 z.1 sigma).mpr
      apply
        (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
          hu ell hflat h2
          (essentialFlat33AugmentedFactorPart (sigma • z.1))).mp
      apply LinearMap.mem_ker.mpr
      simpa [essentialFlat33GoodSocleLocalRelationSpace,
        essentialFlat33SocleLocalObstructionMap] using
        (LinearMap.mem_ker.mp hzGood)

/-- The global suitable-selected predicate.  This is the literal
fixed-degree translation of the existential choice in blueprint Lemma 3.2. -/
def HasEssentialFlat33SuitableSelectedGlobalRegularity
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      HasEssentialFlat33SuitableSelectedGlobalRegularityAt
        hu ell hflat h2 a s m sigma

/-- Globally, suitable selected regularity and the visible-good local
relation criterion are definitionally different but propositionally
equivalent. -/
theorem essentialFlat33_suitableSelectedGlobalRegularity_iff_visibleGood
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33SuitableSelectedGlobalRegularity
        hu ell hflat h2 a s ↔
      HasEssentialFlat33VisibleGoodSocleLocalRelation
        hu ell hflat h2 a s := by
  constructor <;> intro h m sigma hsigma hsigmaSocle
  · exact
      (essentialFlat33_suitableSelectedGlobalRegularityAt_iff_good_not_le_invisible
        hu ell hflat h2 a s m sigma).mp
        (h m sigma hsigma hsigmaSocle)
  · exact
      (essentialFlat33_suitableSelectedGlobalRegularityAt_iff_good_not_le_invisible
        hu ell hflat h2 a s m sigma).mpr
        (h m sigma hsigma hsigmaSocle)

/-! ## Rank-level corrected blueprint boundary -/

/-- Rank-level form of suitable selected global regularity under the genuine
independent, gcd-free essential `(3,3)` hypotheses. -/
def HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
      (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      HasHilbertBurchMinors33
          (residualFunctional B p u) h2 s →
      HasEssentialFlat33SuitableSelectedGlobalRegularity
        hu ell hflat h2 a s

/-- The rank-level suitable-selected statement is exactly the established
visible-good endpoint.  In particular, consumers may expose the literal
blueprint wording without reintroducing an arbitrary selected relation. -/
theorem gcdFreeRankThreeEssential_suitableSelectedGlobalRegularity_iff_visibleGood :
    HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity ↔
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation := by
  constructor <;>
    intro h B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  · exact
      (essentialFlat33_suitableSelectedGlobalRegularity_iff_visibleGood
        hu ell hflat h2 a s).mp
        (h B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
          a s ha hs)
  · exact
      (essentialFlat33_suitableSelectedGlobalRegularity_iff_visibleGood
        hu ell hflat h2 a s).mpr
        (h B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
          a s ha hs)

/-- Direct implication used by rank-three assembly. -/
theorem hasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation_of_suitableSelectedGlobalRegularity
    (hregular :
      HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity) :
    HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation :=
  gcdFreeRankThreeEssential_suitableSelectedGlobalRegularity_iff_visibleGood.mp
    hregular

end TernarySextic
