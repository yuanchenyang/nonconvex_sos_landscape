import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Blueprint-faithful socle-selected cubic restriction

The kernel of the augmented Hilbert--Burch matrix presents relations in the
conormal module of the flat length-three scheme.  Lifting *every* such
relation is stronger than the restriction theorem used in blueprint Lemma
3.2: the natural map from `I_X / I_Z I_X` to `I_Z / I_Z^2` need not be
injective.

The predicate in this file retains only the actual local section used by the
blueprint.  At a maximal component, choose a coefficient vector whose
augmented row product vanishes modulo that maximal ideal.  Multiplication by
a nonzero socle element makes it an exact augmented relation.  The remaining
regularity input is that the first five coordinates of this one selected
relation, and all their flat-algebra multiples, have honest cubic syzygy
lifts. -/

/-- An augmented coefficient vector is a visible local relation
representative at `m` if its row product vanishes modulo `m` and its factor
part is nonzero in the residue field. -/
def IsEssentialFlat33VisibleLocalAugmentedRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 7 → FlatOperatorAlgebra hflat) : Prop :=
  (∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s z j ∈
        m.asIdeal) ∧
    maximalResidueVector m (essentialFlat33AugmentedFactorPart z) ≠ 0

/-- The precise local restriction input used by the socle argument.  It asks
for one visible local augmented relation, not surjectivity on the entire
augmented relation module.  Its socle multiple must lie in the universal
honest cubic-syzygy module, which is the fixed-degree form of lifting that
one local section and all its algebra multiples through `E(6)`. -/
def HasEssentialFlat33SocleSelectedCubicRestrictionLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ z : Fin 7 → FlatOperatorAlgebra hflat,
        IsEssentialFlat33VisibleLocalAugmentedRelation hflat a s m z ∧
          essentialFlat33AugmentedFactorPart (sigma • z) ∈
            universalFlatCubicSyzygySubmodule hflat u hu

/-- Completely explicit fixed-degree version of the selected restriction
input.  Only the three products by a fixed real basis of the length-three
flat algebra are required, and each is accompanied by its honest cubic
coefficient syzygy. -/
def HasEssentialFlat33SocleSelectedCubicFinBasisRestrictionLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ z : Fin 7 → FlatOperatorAlgebra hflat,
        IsEssentialFlat33VisibleLocalAugmentedRelation hflat a s m z ∧
          ∀ j : Fin 3,
            ∃ f : Fin 5 → Form 3,
              f ∈ LinearMap.ker
                  (indexedFormMulMap (b := 3)
                    (admissiblePointCubics u hu)) ∧
                flatRhoThreeVector hflat f = fun i ↦
                  flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                    essentialFlat33AugmentedFactorPart (sigma • z) i

/-- The universal-module and explicit three-lift formulations of the
socle-selected regularity input are equivalent. -/
theorem essentialFlat33_socleSelectedCubicRestrictionLifts_iff_finBasis
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33SocleSelectedCubicRestrictionLifts
        hu ell hflat a s ↔
      HasEssentialFlat33SocleSelectedCubicFinBasisRestrictionLifts
        hu ell hflat h2 a s := by
  constructor
  · intro hselected m sigma hsigma hsigmaSocle
    obtain ⟨z, hzLocal, hzUniversal⟩ :=
      hselected m sigma hsigma hsigmaSocle
    refine ⟨z, hzLocal, ?_⟩
    intro j
    exact hzUniversal
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
  · intro hfinite m sigma hsigma hsigmaSocle
    obtain ⟨z, hzLocal, hzFinite⟩ :=
      hfinite m sigma hsigma hsigmaSocle
    refine ⟨z, hzLocal, ?_⟩
    apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
      hu ell hflat
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
      (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
    intro j
    obtain ⟨f, hfKernel, hfRho⟩ := hzFinite j
    exact ⟨f, hfKernel, hfRho⟩

/-! ## The exact selected degree-six correction -/

/-- Individual, blueprint-faithful correction criterion.  A prescribed flat
coefficient vector represented by `c` has an honest cubic syzygy lift exactly
when the degree-six product of `c` belongs to
`L · (I_Z)_3`.  This is the finite algebra statement behind restricting the
syzygy sheaf, specialized to only one selected section. -/
theorem flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c : Fin 5 → Form 3) :
    flatRhoThreeVector hflat c ∈
        flatCubicSyzygyClassSpace hflat u hu ↔
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat)) := by
  let E := flatRhoThreeVector hflat
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  rw [← map_rankOneCoefficientKernel_eq_product hflat u hu]
  constructor
  · rintro ⟨f, hfT, hfE⟩
    refine ⟨c - f, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change E (c - f) = 0
      rw [map_sub, hfE, sub_self]
    · change T (c - f) = T c
      rw [map_sub, LinearMap.mem_ker.mp hfT, sub_zero]
  · rintro ⟨d, hdE, hdT⟩
    refine ⟨c - d, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change T (c - d) = 0
      rw [map_sub, hdT, sub_self]
    · change E (c - d) = E c
      rw [map_sub, LinearMap.mem_ker.mp hdE]
      exact sub_zero (E c)

/-- Selected degree-six base-locus obligation.  For the three required flat
basis multiples, it asks for a cubic coefficient lift whose factor product
lies in `L · (I_Z)_3`.  Unlike the ambient intersection condition from
`EssentialFlat33RelativeSaturation`, this retains the selected local row and
is neither enlarged to all augmented relations nor to all of `K^2`. -/
def HasEssentialFlat33SocleSelectedDegreeSixProductCorrections
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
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
                  (Submodule.span ℝ
                    (Set.range (admissiblePointCubics u hu)))
                  (LinearMap.ker (flatRhoThree hflat))

/-- The selected three-section lifting theorem is exactly the selected
degree-six product correction above.  The proof performs the actual
coefficient correction in both directions. -/
theorem essentialFlat33_socleSelectedCubicFinBasisLifts_iff_degreeSixProductCorrections
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33SocleSelectedCubicFinBasisRestrictionLifts
        hu ell hflat h2 a s ↔
      HasEssentialFlat33SocleSelectedDegreeSixProductCorrections
        hu ell hflat h2 a s := by
  constructor
  · intro hlift m sigma hsigma hsigmaSocle
    obtain ⟨z, hzLocal, hzLift⟩ := hlift m sigma hsigma hsigmaSocle
    refine ⟨z, hzLocal, ?_⟩
    intro j
    obtain ⟨f, hfKernel, hfRho⟩ := hzLift j
    refine ⟨f, hfRho, ?_⟩
    apply (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat f).mp
    exact ⟨f, hfKernel, rfl⟩
  · intro hcorrect m sigma hsigma hsigmaSocle
    obtain ⟨z, hzLocal, hzCorrect⟩ :=
      hcorrect m sigma hsigma hsigmaSocle
    refine ⟨z, hzLocal, ?_⟩
    intro j
    obtain ⟨c, hcRho, hcProduct⟩ := hzCorrect j
    have hcClass :=
      (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
        hu ell hflat c).mpr hcProduct
    rw [hcRho] at hcClass
    exact hcClass

private def selectedAugmentedCoefficientVector
    {R : Type*} [Zero R]
    (c : Fin 5 → R) (b : Fin 2 → R) : Fin 7 → R :=
  ![c 0, c 1, c 2, c 3, c 4, b 0, b 1]

@[simp] private theorem selectedAugmentedFactorPart_coefficientVector
    {R : Type*} [Semiring R]
    (c : Fin 5 → R) (b : Fin 2 → R) :
    essentialFlat33AugmentedFactorPart
        (selectedAugmentedCoefficientVector c b) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] private theorem selectedResidue_mul
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (r t : FlatOperatorAlgebra hflat) :
    flatMaximalResidueQuotientMk hflat m (r * t) =
      flatMaximalResidueQuotientMk hflat m r *
        flatMaximalResidueQuotientMk hflat m t := rfl

@[simp] private theorem selectedResidue_sub
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (r t : FlatOperatorAlgebra hflat) :
    flatMaximalResidueQuotientMk hflat m (r - t) =
      flatMaximalResidueQuotientMk hflat m r -
        flatMaximalResidueQuotientMk hflat m t := rfl

@[simp] private theorem selectedResidue_one
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    flatMaximalResidueQuotientMk hflat m 1 = 1 := rfl

/-- Generic complementary-idempotent facts, proved before specializing to
the flat algebra so all self-module operations use one coherent ring
instance. -/
theorem one_sub_idempotent_selectedSocle_data
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (e : R)
    (he : IsIdempotentElem e) (hm : m.asIdeal = R ∙ e) :
    let sigma := 1 - e
    sigma ≠ 0 ∧ sigma ∈ m.asIdeal.annihilator ∧
      ∀ c : Fin 5 → R,
        maximalResidueVector m (fun i ↦ sigma * c i) =
          maximalResidueVector m c := by
  have heM : e ∈ m.asIdeal := by
    rw [hm]
    exact Submodule.mem_span_singleton_self e
  have hsigma : (1 - e : R) ≠ 0 := by
    intro hsigmaZero
    have heOne : e = 1 := (sub_eq_zero.mp hsigmaZero).symm
    have hOne : (1 : R) ∈ m.asIdeal := by
      rw [← heOne]
      exact heM
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one m.asIdeal).mpr hOne)
  have hsigmaSocle : (1 - e : R) ∈ m.asIdeal.annihilator := by
    apply Submodule.mem_annihilator.mpr
    intro x hx
    have hxSpan : x ∈ R ∙ e := by
      rw [← hm]
      exact hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxSpan
    rw [← hr]
    change (1 - e) * (r * e) = 0
    calc
      (1 - e) * (r * e) = r * ((1 - e) * e) := by ac_rfl
      _ = r * 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      _ = 0 := mul_zero r
  refine ⟨hsigma, hsigmaSocle, ?_⟩
  intro c
  funext i
  change Ideal.Quotient.mk m.asIdeal ((1 - e) * c i) =
    Ideal.Quotient.mk m.asIdeal (c i)
  apply (Submodule.Quotient.eq m.asIdeal).2
  have hdiff : (1 - e) * c i - c i = -(e * c i) := by ring
  rw [hdiff]
  exact m.asIdeal.neg_mem (m.asIdeal.mul_mem_right (c i) heM)

/-- The local conormal dimension count produces a visible augmented row
relation representative before any global regularity input is used. -/
theorem exists_essentialFlat33_visibleLocalAugmentedRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ z : Fin 7 → FlatOperatorAlgebra hflat,
      IsEssentialFlat33VisibleLocalAugmentedRelation hflat a s m z := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided :=
    Ideal.instIsTwoSided m.asIdeal
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let qm := @Ideal.Quotient.mk
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  have hqm : Function.Surjective qm :=
    @Ideal.Quotient.mk_surjective
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  obtain ⟨c, b, hcne, hrelation⟩ :=
    exists_nonzero_essentialFlat33_maximalResidueConormalRelation a s m
  choose cLift hcLift using fun i : Fin 5 ↦ hqm (c i)
  choose bLift hbLift using fun k : Fin 2 ↦ hqm (b k)
  let z : Fin 7 → FlatOperatorAlgebra hflat :=
    selectedAugmentedCoefficientVector cLift bLift
  have hzInvisible : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s z j ∈
        m.asIdeal := by
    intro j
    apply (@Ideal.Quotient.eq_zero_iff_mem
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
        (essentialFlat33AugmentedFlatRelationMap hflat a s z j)
        twoSided).mp
    have hj := hrelation j
    change qm
      (essentialFlat33AugmentedFlatRelationMap hflat a s z j) = 0
    rw [essentialFlat33AugmentedFlatRelationMap_apply, map_sum]
    have hquot (x : FlatOperatorAlgebra hflat) :
        flatMaximalResidueQuotientMk hflat m x = qm x := rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_five]
    simp [z, selectedAugmentedCoefficientVector,
      essentialFlat33AugmentedColumns, map_mul, hcLift, hbLift]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two,
      essentialFlat33MaximalResidueFactorColumns,
      essentialFlat33MaximalResidueHilbertBurchColumns,
      maximalResidueFlatRhoOne, flatRhoOne_apply, hquot] at hj
    have hneg (x : Form 1) :
        qm (flatOperatorGenerator hflat (-x)) =
          -qm (flatOperatorGenerator hflat x) := by
      change qm (flatRhoOne hflat (-x)) = -qm (flatRhoOne hflat x)
      rw [map_neg, map_neg]
    have hneg0 := hneg (s 0 j)
    have hneg1 := hneg (s 1 j)
    linear_combination hj + b 0 * hneg0 + b 1 * hneg1
  refine ⟨z, hzInvisible, ?_⟩
  rw [selectedAugmentedFactorPart_coefficientVector]
  intro hzero
  apply hcne
  funext i
  exact (hcLift i).symm.trans (congrFun hzero i)

/-- Full augmented restriction surjectivity implies the smaller
socle-selected statement.  This is only a comparison theorem: the converse
is neither used nor asserted. -/
theorem essentialFlat33_socleSelectedCubicRestrictionLifts_of_fullSurjectivity
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hfull : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s) :
    HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s := by
  intro m sigma hsigma hsigmaSocle
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided :=
    Ideal.instIsTwoSided m.asIdeal
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let qm := @Ideal.Quotient.mk
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  have hqm : Function.Surjective qm :=
    @Ideal.Quotient.mk_surjective
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  obtain ⟨c, b, hcne, hrelation⟩ :=
    exists_nonzero_essentialFlat33_maximalResidueConormalRelation a s m
  choose cLift hcLift using fun i : Fin 5 ↦ hqm (c i)
  choose bLift hbLift using fun k : Fin 2 ↦ hqm (b k)
  let z : Fin 7 → FlatOperatorAlgebra hflat :=
    selectedAugmentedCoefficientVector cLift bLift
  have hzInvisible : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s z j ∈
        m.asIdeal := by
    intro j
    apply (@Ideal.Quotient.eq_zero_iff_mem
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
        (essentialFlat33AugmentedFlatRelationMap hflat a s z j)
        twoSided).mp
    have hj := hrelation j
    change qm
      (essentialFlat33AugmentedFlatRelationMap hflat a s z j) = 0
    rw [essentialFlat33AugmentedFlatRelationMap_apply, map_sum]
    have hquot (x : FlatOperatorAlgebra hflat) :
        flatMaximalResidueQuotientMk hflat m x = qm x := rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_five]
    simp [z, selectedAugmentedCoefficientVector,
      essentialFlat33AugmentedColumns, map_mul, hcLift, hbLift]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two,
      essentialFlat33MaximalResidueFactorColumns,
      essentialFlat33MaximalResidueHilbertBurchColumns,
      maximalResidueFlatRhoOne, flatRhoOne_apply, hquot] at hj
    have hneg (x : Form 1) :
        qm (flatOperatorGenerator hflat (-x)) =
          -qm (flatOperatorGenerator hflat x) := by
      change qm (flatRhoOne hflat (-x)) = -qm (flatRhoOne hflat x)
      rw [map_neg, map_neg]
    have hneg0 := hneg (s 0 j)
    have hneg1 := hneg (s 1 j)
    linear_combination hj + b 0 * hneg0 + b 1 * hneg1
  have hzVisible : maximalResidueVector m
      (essentialFlat33AugmentedFactorPart z) ≠ 0 := by
    rw [selectedAugmentedFactorPart_coefficientVector]
    intro hzero
    apply hcne
    funext i
    exact (hcLift i).symm.trans (congrFun hzero i)
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzInvisible
  refine ⟨z, ⟨hzInvisible, hzVisible⟩, ?_⟩
  intro r
  have hrSigmaZ : r • (sigma • z) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem r hsigmaZ
  have hclass := hfull (r • (sigma • z)) hrSigmaZ
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hclass

/-- The selected lift already supplies a nonzero honest socle class. -/
theorem exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hselected : HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector sigma c ≠ 0 ∧
        leftMulVector sigma c ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨z, hzLocal, hzUniversal⟩ :=
    hselected m sigma hsigma hsigmaSocle
  let c := essentialFlat33AugmentedFactorPart z
  have hcne := leftMulVector_ne_zero_of_maximalResidue_ne_zero
    m sigma hsigma hsigmaSocle c hzLocal.2
  have hfactor : essentialFlat33AugmentedFactorPart (sigma • z) =
      leftMulVector sigma c := by
    funext i
    rfl
  refine ⟨c, hcne, ?_⟩
  rw [← hfactor]
  simpa only [one_mul] using hzUniversal (1 : FlatOperatorAlgebra hflat)

/-- The SOCP Hessian argument eliminates the nilradical using only the
socle-selected lift, rather than full augmented restriction surjectivity. -/
theorem flatOperator_nilradical_eq_bot_of_essentialFlat33_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hselected : HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s) :
    nilradical (FlatOperatorAlgebra hflat) = ⊥ := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  by_contra hnil
  obtain ⟨m, sigma, hsigma, hsigmaNil, hsigmaSocle⟩ :=
    @exists_nonzero_mem_ideal_maximalSocle_of_artinian
      (FlatOperatorAlgebra hflat) commRingR artinianR
      (nilradical (FlatOperatorAlgebra hflat)) hnil
  have hsigmaM : sigma ∈ m.asIdeal := by
    letI : m.asIdeal.IsPrime := m.isMaximal.isPrime
    exact nilradical_le_prime m.asIdeal hsigmaNil
  obtain ⟨c, hcne, hcClass⟩ :=
    exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_selectedLifts
      hu ell hflat a s hselected m sigma hsigma hsigmaSocle
  have hzero := idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat m.asIdeal sigma hsigmaM hsigmaSocle c hcClass
  exact hcne hzero

/-- After the SOCP step makes the flat algebra reduced, a complementary
idempotent is a nonzero socle element at each maximal component.  Applying
the selected restriction theorem to it gives exactly the three local cubic
basis lifts required by the rank-three endpoint. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_of_socp_and_selectedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hselected : HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  have hnil :=
    flatOperator_nilradical_eq_bot_of_essentialFlat33_selectedLifts
      hB hu hsocp ell hflat a s hselected
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  have hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat) :=
    @hasIdempotentGeneratedMaximalIdeals_of_nilradical_eq_bot
      (FlatOperatorAlgebra hflat) commRingR artinianR hnil
  intro m
  obtain ⟨e, he, hm⟩ := hsplit m
  let sigma : FlatOperatorAlgebra hflat := 1 - e
  obtain ⟨hsigma, hsigmaSocle, hsigmaResidue⟩ :=
    one_sub_idempotent_selectedSocle_data m e he hm
  obtain ⟨z, hzLocal, hzUniversal⟩ :=
    hselected m sigma hsigma hsigmaSocle
  let c := essentialFlat33AugmentedFactorPart z
  let d := essentialFlat33AugmentedFactorPart (sigma • z)
  have hdEq : d = leftMulVector sigma c := by
    funext i
    rfl
  have hdResidue : maximalResidueVector m d =
      maximalResidueVector m c := by
    rw [hdEq]
    exact hsigmaResidue c
  refine ⟨d, ?_, ?_⟩
  · rw [hdResidue]
    exact hzLocal.2
  · intro j
    have hdClass := hzUniversal
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
    obtain ⟨f, hfKernel, hfRho⟩ := hdClass
    exact ⟨f, hfKernel, hfRho⟩

/-! ## Rank-three selected regularity boundary -/

/-- Rank-level form of the genuinely needed essential regularity theorem.
Unlike `HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity`, it asks
only for the socle-selected local relations used by Lemma 3.2. -/
def HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts : Prop :=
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
      HasEssentialFlat33SocleSelectedCubicRestrictionLifts
        hu ell hflat a s

/-- Full rank-level augmented surjectivity implies the sharper selected
rank-level input. -/
theorem hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_fullSurjectivity
    (hfull : HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity) :
    HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  apply essentialFlat33_socleSelectedCubicRestrictionLifts_of_fullSurjectivity
    hu ell hflat a s
  apply hfull B p u hu hfocp hli hgcdFree hrank h1
    ell hflat h2 h3 a s ha
  intro k
  exact relation_of_hasHilbertBurchMinors33
    (residualFunctional B p u) h2 s hs k

/-- The selected rank-level regularity theorem supplies the essential
one-local cubic lifts at an SOCP. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSelectedTheorem
    (hselected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  obtain ⟨a, ha⟩ :=
    exists_essentialFlat33_factorCofactors hu hsocp.1 h1 h2 h3
  obtain ⟨s, _hsLI, _hsrel, hsHB⟩ :=
    exists_hilbertBurchMinors33_of_flat_hilbert
      (residualFunctional B p u) h1 h2 h3
  have hlocal : HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s :=
    hselected B p u hu hsocp.1 hli hgcdFree hrank h1
      ell hflat h2 h3 a s ha hsHB
  exact essentialFlat33_oneLocalCubicFinBasisLifts_of_socp_and_selectedLifts
    hB hu hsocp ell hflat h2 a s hlocal

/-- The selected theorem supplies the faithful nonzero universal residue
endpoint in the essential Hilbert branch. -/
theorem essentialFlat33_nonzeroUniversalResidues_of_gcdFreeSelectedTheorem
    (hselected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
    hu ell hflat h2
  exact
    essentialFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSelectedTheorem
      hselected hB hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat

/-- Blueprint-faithful rank-three interpolation from binary local cubic
lifts and the essential socle-selected regularity theorem. -/
theorem gcdFreeRankFlatInterpolation_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialSocleSelectedLifts
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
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
    · exact
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
            (hbinary B p u hu hsocp.1 hli hgcdFree hrank h1
              ell hflat h2)
    · exact
        essentialFlat33_nonzeroUniversalResidues_of_gcdFreeSelectedTheorem
          hessential hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

/-- Rank-three resolution endpoint whose essential hypothesis is only the
socle-selected fixed-degree lift. -/
theorem gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialSocleSelectedLifts
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialSocleSelectedLifts
      hbinary hessential)

end TernarySextic
