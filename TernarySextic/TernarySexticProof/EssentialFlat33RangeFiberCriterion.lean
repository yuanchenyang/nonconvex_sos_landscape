import TernarySextic.TernarySexticProof.EssentialFlat33SuitableSelectedRegularity
import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The honest degree-three range-fiber criterion

The existential essential endpoint can be checked before choosing any local
conormal vector.  It is enough that the universal honest cubic-syzygy module
have nonzero image in every maximal residue.  Primitive Hilbert--Burch
exactness then augments such an honest factor class by two row coefficients.
Multiplication by the requested socle element stays in the universal
submodule, so the resulting augmented vector belongs to the good local
kernel and remains visible.

This is the minimal fixed-degree target for the base-ideal regularity
argument: prove that one honest universal degree-three range fiber is
nonzero at every maximal component.
-/

/-- A nonzero honest universal range fiber produces a visible good
socle-local relation for every nonzero element annihilating the selected
maximal ideal. -/
theorem essentialFlat33_visibleGoodSocleLocalRelation_of_nonzeroUniversalResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (hnonzero : HasNonzeroUniversalFlatCubicSyzygyResidues
      hu ell hflat) :
    HasEssentialFlat33VisibleGoodSocleLocalRelation
      hu ell hflat h2 a s := by
  intro m sigma _hsigma _hsigmaSocle
  obtain ⟨d, hdSpan, hdne⟩ := hnonzero m
  obtain ⟨c, hcUniversal, hcResidue⟩ :=
    exists_mem_submodule_same_residue_of_mem_residueSpan
      (universalFlatCubicSyzygySubmodule hflat u hu) m d hdSpan
  have hcClass : c ∈ flatCubicSyzygyClassSpace hflat u hu := by
    simpa only [one_mul] using hcUniversal (1 : FlatOperatorAlgebra hflat)
  have hcAugmented : c ∈
      essentialFlat33AugmentedFactorRelationSpace hflat a s :=
    flatCubicSyzygyClassSpace_le_essentialFlat33AugmentedFactorRelationSpace
      hu h1 h2 ell hflat a ha s hs hcClass
  obtain ⟨k, hkKernel, hkFactor⟩ := hcAugmented
  have hkFactor' : essentialFlat33AugmentedFactorPart k = c := by
    exact hkFactor
  let kLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨k, by
      apply (mem_essentialFlat33LocalAugmentedRelationSpace_iff
        hflat a s m k).mpr
      intro j
      rw [LinearMap.mem_ker.mp hkKernel]
      exact m.asIdeal.zero_mem⟩
  have hkVisible : maximalResidueVector m
      (essentialFlat33AugmentedFactorPart k) ≠ 0 := by
    rw [hkFactor', hcResidue]
    exact hdne
  have hsigmaUniversal :
      essentialFlat33AugmentedFactorPart (sigma • k) ∈
        universalFlatCubicSyzygySubmodule hflat u hu := by
    have hsmul :=
      (universalFlatCubicSyzygySubmodule hflat u hu).smul_mem
        sigma hcUniversal
    rw [← hkFactor'] at hsmul
    simpa [Pi.smul_apply, smul_eq_mul] using hsmul
  apply SetLike.not_le_iff_exists.mpr
  refine ⟨kLocal, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    apply
      (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
        hu ell hflat h2
        (essentialFlat33AugmentedFactorPart (sigma • k))).mpr
    exact hsigmaUniversal
  · intro hkInvisible
    apply hkVisible
    exact (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m k).mp hkInvisible |>.2

/-- Rank-level universal-residue input for the genuine essential branch. -/
def HasGcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues : Prop :=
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
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3),
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat

/-- Nonzero honest universal range fibers imply the corrected
blueprint-facing suitable-selected regularity theorem. -/
theorem hasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity_of_nonzeroUniversalResidues
    (hnonzero :
      HasGcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues) :
    HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity := by
  apply
    gcdFreeRankThreeEssential_suitableSelectedGlobalRegularity_iff_visibleGood.mpr
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  exact
    essentialFlat33_visibleGoodSocleLocalRelation_of_nonzeroUniversalResidues
      hu h1 h2 ell hflat a ha s hs
      (hnonzero B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3)

end TernarySextic
