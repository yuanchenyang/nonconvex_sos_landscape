import TernarySextic.TernarySexticProof.EssentialFlat33SocleSelectedCubicRestriction
import TernarySextic.TernarySexticProof.EssentialFlat33RelativeSaturation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Automatic kernel-square landing for the selected sections

The Hilbert--Burch degree-four exactness already controls the selected local
relations much more sharply than an arbitrary degree-six intersection.  For
each of the three required flat-basis multiples, it constructs a cubic
coefficient lift whose product lies in `(I_Z)_3^2`.  Consequently the only
remaining base-locus regularity step is to move these three special products
from `(I_Z)_3^2` into `L · (I_Z)_3`. -/

/-- Fix one visible local augmented relation using the unconditional local
conormal dimension count.  Fixing it prevents the remaining theorem from
silently ranging over the whole augmented relation space. -/
def essentialFlat33SelectedLocalAugmentedRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 7 → FlatOperatorAlgebra hflat :=
  Classical.choose
    (exists_essentialFlat33_visibleLocalAugmentedRelation hflat a s m)

/-- The fixed selected relation is visible and its row product lies in the
chosen maximal ideal. -/
theorem essentialFlat33SelectedLocalAugmentedRelation_visible
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    IsEssentialFlat33VisibleLocalAugmentedRelation hflat a s m
      (essentialFlat33SelectedLocalAugmentedRelation hflat a s m) :=
  Classical.choose_spec
    (exists_essentialFlat33_visibleLocalAugmentedRelation hflat a s m)

/-- The local conormal relation, its socle multiple, and each of the three
flat-basis multiples admit cubic lifts landing in the square of the cubic
apolar ideal piece.  This conclusion is unconditional under the genuine
essential `(3,3)` Hilbert--Burch presentation. -/
theorem exists_essentialFlat33_selectedFinBasisLifts_product_mem_cubicKernelSquare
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
      (residualFunctional B p u) h2 s) :
    ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (sigma : FlatOperatorAlgebra hflat),
      sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
        ∃ z : Fin 7 → FlatOperatorAlgebra hflat,
          IsEssentialFlat33VisibleLocalAugmentedRelation hflat a s m z ∧
            ∀ j : Fin 3,
              ∃ c : Fin 5 → Form 3,
                flatRhoThreeVector hflat c = (fun i ↦
                  flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                    essentialFlat33AugmentedFactorPart (sigma • z) i) ∧
                indexedFormMulMap (admissiblePointCubics u hu) c ∈
                  submoduleProduct
                    (LinearMap.ker (flatRhoThree hflat))
                    (LinearMap.ker (flatRhoThree hflat)) := by
  intro m sigma _hsigma hsigmaSocle
  obtain ⟨z, hzLocal⟩ :=
    exists_essentialFlat33_visibleLocalAugmentedRelation hflat a s m
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzLocal.1
  refine ⟨z, hzLocal, ?_⟩
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrSigmaZ : r • (sigma • z) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
        r hsigmaZ
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs (r • (sigma • z)) hrSigmaZ
  refine ⟨c, ?_, hcSquare⟩
  rw [hcRho]
  funext i
  rfl

/-- The genuinely missing selected saturation step.  It is imposed only on
cubic lifts of the three basis multiples of the fixed socle-local relation.
The target-restriction and kernel-square hypotheses exclude the unrelated
ambient-intersection elements which make full relative saturation false. -/
def HasEssentialFlat33SelectedKernelSquareToFactorKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∀ (j : Fin 3) (c : Fin 5 → Form 3),
        let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
        flatRhoThreeVector hflat c = (fun i ↦
          flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
            essentialFlat33AugmentedFactorPart (sigma • z) i) →
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
            submoduleProduct
              (LinearMap.ker (flatRhoThree hflat))
              (LinearMap.ker (flatRhoThree hflat)) →
          indexedFormMulMap (admissiblePointCubics u hu) c ∈
            submoduleProduct
              (Submodule.span ℝ
                (Set.range (admissiblePointCubics u hu)))
              (LinearMap.ker (flatRhoThree hflat))

/-- Hilbert--Burch exactness plus only the selected `K² → L K` upgrade
supplies the exact three-section degree-six corrections. -/
theorem essentialFlat33_socleSelectedDegreeSixProductCorrections_of_kernelSquareUpgrade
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
    (hupgrade : HasEssentialFlat33SelectedKernelSquareToFactorKernel
      hu ell hflat h2 a s) :
    HasEssentialFlat33SocleSelectedDegreeSixProductCorrections
      hu ell hflat h2 a s := by
  intro m sigma hsigma hsigmaSocle
  let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
  have hzLocal : IsEssentialFlat33VisibleLocalAugmentedRelation
      hflat a s m z :=
    essentialFlat33SelectedLocalAugmentedRelation_visible hflat a s m
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzLocal.1
  refine ⟨z, hzLocal, ?_⟩
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrSigmaZ : r • (sigma • z) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
        r hsigmaZ
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs (r • (sigma • z)) hrSigmaZ
  have hcTarget : flatRhoThreeVector hflat c = (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
        essentialFlat33AugmentedFactorPart (sigma • z) i) := by
    rw [hcRho]
    funext i
    rfl
  refine ⟨c, hcTarget, ?_⟩
  exact hupgrade m sigma hsigma hsigmaSocle j c hcTarget hcSquare

/-- Rank-level statement of the sole selected saturation upgrade left after
the unconditional local/Hilbert--Burch reductions. -/
def HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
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
      HasEssentialFlat33SelectedKernelSquareToFactorKernel
        hu ell hflat h2 a s

/-- The rank-level selected `K² → L K` theorem supplies the sharp
socle-selected cubic restriction theorem. -/
theorem hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_selectedKernelSquareUpgrade
    (hupgrade :
      HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel) :
    HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  have hlocalUpgrade : HasEssentialFlat33SelectedKernelSquareToFactorKernel
      hu ell hflat h2 a s :=
    hupgrade B p u hu hfocp hli hgcdFree hrank h1
      ell hflat h2 h3 a s ha hs
  have hcorrect : HasEssentialFlat33SocleSelectedDegreeSixProductCorrections
      hu ell hflat h2 a s :=
    essentialFlat33_socleSelectedDegreeSixProductCorrections_of_kernelSquareUpgrade
      hu h1 h2 ell hflat a ha s hs hlocalUpgrade
  have hfinite :
      HasEssentialFlat33SocleSelectedCubicFinBasisRestrictionLifts
        hu ell hflat h2 a s :=
    (essentialFlat33_socleSelectedCubicFinBasisLifts_iff_degreeSixProductCorrections
      hu ell hflat h2 a s).mpr hcorrect
  exact
    (essentialFlat33_socleSelectedCubicRestrictionLifts_iff_finBasis
      hu ell hflat h2 a s).mpr hfinite

end TernarySextic
