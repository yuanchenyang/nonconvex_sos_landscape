import TernarySextic.TernarySexticProof.BinaryFlat33SelectedPivotPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # Pivot-independent global persistence in binary flat `(3,3)`

The scalar pivot is an affine chart used to manufacture an honest factor
syzygy.  Blueprint Lemma 3.2 does not require one chart to work at every
local component.  This file therefore separates three quantifier levels:

* the earlier fixed-pivot predicate, `∃ k, ∀ m`;
* a locally pivoted sufficient condition, `∀ m, ∃ k`;
* the chart-independent global conclusion actually used by the Hessian,
  namely one suitable visible socle relation and its three honest factor
  lifts.

The last condition is the smallest direct formal interface for the global
regularity argument in Lemma 3.2.  No current theorem derives it from the
FOCP/CI hypotheses alone.
-/

/-- Allow the nonzero scalar pivot to depend on the maximal component and
socle scalar. -/
def HasBinaryFlat33SocleLocallyPivotedCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (_hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ k : Fin 5, c k ≠ 0 ∧
        ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
          IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
            ∀ j : Fin 3,
              ∃ w : Fin 5 → Form 3,
                w ∈ LinearMap.ker
                    (indexedFormMulMap (b := 3)
                      (flat33ScalarPivotQuadrics a c k)) ∧
                  flatRhoThreeVector hflat w = fun i ↦
                    flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                      leftMulVector sigma z i

/-- A fixed pivot is, tautologically, a valid locally chosen pivot. -/
theorem binaryFlat33_socleLocallyPivotedLifts_of_fixedAdaptedPivotLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleAdaptedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k) :
    HasBinaryFlat33SocleLocallyPivotedCubicFinBasisLifts
      hu ell hflat h2 a c := by
  intro m sigma hsigma hsigmaSocle
  obtain ⟨z, hzVisible, hzLift⟩ :=
    hlift m sigma hsigma hsigmaSocle
  exact ⟨k, hk, z, hzVisible, hzLift⟩

/-- Chart-independent conclusion of binary Lemma 3.2: choose a visible
local cofactor relation jointly with honest factor-cubic lifts of its
three socle-localized flat-basis multiples. -/
def HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
        IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
          ∀ j : Fin 3,
            ∃ v : Fin 5 → Form 3,
              v ∈ LinearMap.ker
                  (indexedFormMulMap (b := 3)
                    (admissiblePointCubics u hu)) ∧
                flatRhoThreeVector hflat v = fun i ↦
                  flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                    leftMulVector sigma z i

/-- A pivot may vary locally: scalar-pivot conversion is pointwise and
therefore still produces the pivot-independent global lifts. -/
theorem binaryFlat33_socleAdaptedGlobalLifts_of_locallyPivotedLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (hlift : HasBinaryFlat33SocleLocallyPivotedCubicFinBasisLifts
      hu ell hflat h2 a c) :
    HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
      hu ell hflat h2 a c := by
  intro m sigma hsigma hsigmaSocle
  obtain ⟨k, hk, z, hzVisible, hzLift⟩ :=
    hlift m sigma hsigma hsigmaSocle
  let d : Fin 5 → FlatOperatorAlgebra hflat := leftMulVector sigma z
  have hdKernel : d ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    have hsigmaZ : sigma • z ∈
        LinearMap.ker (flat33CofactorRelationMap a c) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle
          z hzVisible.1
    simpa only [Pi.smul_apply, smul_eq_mul] using hsigmaZ
  refine ⟨z, hzVisible, ?_⟩
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrd : (fun i ↦ r * d i) ∈
      LinearMap.ker (flat33CofactorRelationMap a c) :=
    (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem r hdKernel
  obtain ⟨w, hwKernel, hwRho⟩ := hzLift j
  exact exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
    hu ell hflat e g a c hdecomp k hk (fun i ↦ r * d i) hrd w
      (LinearMap.mem_ker.mp hwKernel) hwRho

/-! ## Exact global endpoint used by SOCP strictness -/

/-- The chart-independent finite-basis lifts give a nonzero universal
socle-supported factor-syzygy class. -/
theorem exists_visible_universal_binaryFlat33SocleClass_of_adaptedGlobalLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hlift : HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
      hu ell hflat h2 a c)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
      IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
        leftMulVector sigma z ≠ 0 ∧
          leftMulVector sigma z ∈
            universalFlatCubicSyzygySubmodule hflat u hu := by
  obtain ⟨z, hzVisible, hzLift⟩ :=
    hlift m sigma hsigma hsigmaSocle
  let d : Fin 5 → FlatOperatorAlgebra hflat := leftMulVector sigma z
  have hdNe : d ≠ 0 :=
    leftMulVector_ne_zero_of_maximalResidue_ne_zero
      m sigma hsigma hsigmaSocle z hzVisible.2
  refine ⟨z, hzVisible, hdNe, ?_⟩
  apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
    hu ell hflat
    (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
    (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
  intro j
  exact hzLift j

/-- Minimal pivot-free global regularity condition: at each component and
nonzero socle scalar there is one visible cofactor relation whose
socle-supported vector is an honest universal factor-syzygy class. -/
def HasBinaryFlat33SocleAdaptedUniversalClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
        IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
          leftMulVector sigma z ∈
            universalFlatCubicSyzygySubmodule hflat u hu

/-- The three fixed-basis global lifts are exactly one visible universal
socle class.  Thus this condition contains no surplus correction or pivot
surjectivity assertion. -/
theorem binaryFlat33_socleAdaptedGlobalLifts_iff_universalClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
        hu ell hflat h2 a c ↔
      HasBinaryFlat33SocleAdaptedUniversalClass
        hu ell hflat a c := by
  constructor
  · intro hlift m sigma hsigma hsigmaSocle
    obtain ⟨z, hzVisible, _hzNe, hzUniversal⟩ :=
      exists_visible_universal_binaryFlat33SocleClass_of_adaptedGlobalLifts
        hu ell hflat h2 a c hlift m sigma hsigma hsigmaSocle
    exact ⟨z, hzVisible, hzUniversal⟩
  · intro huniversal m sigma hsigma hsigmaSocle
    obtain ⟨z, hzVisible, hzUniversal⟩ :=
      huniversal m sigma hsigma hsigmaSocle
    refine ⟨z, hzVisible, ?_⟩
    intro j
    exact hzUniversal
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)

/-- SOCP strictness eliminates the nilradical from the pivot-independent
global Lemma 3.2 endpoint. -/
theorem flatOperator_nilradical_eq_bot_of_binaryFlat33_adaptedGlobalLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hlift : HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
      hu ell hflat h2 a c) :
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
  obtain ⟨z, _hzVisible, hzNe, hzUniversal⟩ :=
    exists_visible_universal_binaryFlat33SocleClass_of_adaptedGlobalLifts
      hu ell hflat h2 a c hlift m sigma hsigma hsigmaSocle
  have hzClass : leftMulVector sigma z ∈
      flatCubicSyzygyClassSpace hflat u hu := by
    simpa only [one_mul] using
      hzUniversal (1 : FlatOperatorAlgebra hflat)
  have hzero := idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat m.asIdeal sigma hsigmaM hsigmaSocle z hzClass
  exact hzNe hzero

/-- Reducedness supplies complementary idempotents, turning the global
socle-local lifts into the binary nonzero-residue endpoint. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_adaptedGlobalLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hlift : HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
      hu ell hflat h2 a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  have hnil :=
    flatOperator_nilradical_eq_bot_of_binaryFlat33_adaptedGlobalLifts
      hB hu hsocp ell hflat h2 a c hlift
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  have hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat) :=
    @hasIdempotentGeneratedMaximalIdeals_of_nilradical_eq_bot
      (FlatOperatorAlgebra hflat) commRingR artinianR hnil
  intro m
  obtain ⟨eIdem, heIdem, hm⟩ := hsplit m
  let sigma : FlatOperatorAlgebra hflat := 1 - eIdem
  obtain ⟨hsigma, hsigmaSocle, hsigmaResidue⟩ :=
    one_sub_idempotent_selectedSocle_data m eIdem heIdem hm
  obtain ⟨z, hzVisible, hzLift⟩ :=
    hlift m sigma hsigma hsigmaSocle
  let d := leftMulVector sigma z
  have hdResidue : maximalResidueVector m d = maximalResidueVector m z :=
    hsigmaResidue z
  refine ⟨d, ?_, hzLift⟩
  rw [hdResidue]
  exact hzVisible.2

/-! ## Rank-level boundaries -/

/-- Rank-level version of the pivot-independent global Lemma 3.2 endpoint.
This is weaker than demanding one scalar pivot work at all components. -/
def HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence : Prop :=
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
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
        hu ell hflat h2 a c

/-- Rank-level form of the minimal pivot-free global input.  It asks only
for one suitable visible universal socle class, with no pivot and no
surjectivity assertion. -/
def HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence : Prop :=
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
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33SocleAdaptedUniversalClass hu ell hflat a c

/-- Rank-level version allowing the scalar chart to vary with the local
component and socle scalar. -/
def HasGcdFreeRankThreeBinarySocleLocallyPivotedPersistence : Prop :=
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
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33SocleLocallyPivotedCubicFinBasisLifts
        hu ell hflat h2 a c

/-- The earlier fixed-pivot premise implies the weaker global endpoint. -/
theorem hasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence_of_fixedPivot
    (hpersist : HasGcdFreeRankThreeBinarySocleAdaptedPivotPersistence) :
    HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  obtain ⟨k, hk, hlift⟩ :=
    hpersist B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
      e g a c he hg hdecomp
  apply binaryFlat33_socleAdaptedGlobalLifts_of_locallyPivotedLifts
    hu ell hflat h2 e g a c hdecomp
  exact binaryFlat33_socleLocallyPivotedLifts_of_fixedAdaptedPivotLifts
    hu ell hflat h2 a c k hk hlift

/-- Component-dependent pivots also imply the global endpoint; no common
pivot extraction is needed. -/
theorem hasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence_of_locallyPivoted
    (hpersist : HasGcdFreeRankThreeBinarySocleLocallyPivotedPersistence) :
    HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  exact binaryFlat33_socleAdaptedGlobalLifts_of_locallyPivotedLifts
    hu ell hflat h2 e g a c hdecomp
      (hpersist B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
        e g a c he hg hdecomp)

/-- The minimal universal-class rank premise is equivalent to the
finite-basis global persistence interface used downstream. -/
theorem hasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence_of_universal
    (hpersist :
      HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence) :
    HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  apply (binaryFlat33_socleAdaptedGlobalLifts_iff_universalClass
    hu ell hflat h2 a c).2
  exact hpersist B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp

theorem hasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence_of_global
    (hpersist : HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence) :
    HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  apply (binaryFlat33_socleAdaptedGlobalLifts_iff_universalClass
    hu ell hflat h2 a c).1
  exact hpersist B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp

theorem gcdFreeRankThree_binarySocleAdaptedGlobalPersistence_iff_universal :
    HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence ↔
      HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence := by
  exact ⟨
    hasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence_of_global,
    hasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence_of_universal⟩

/-- The global rank premise supplies the binary one-local endpoint exactly
where SOCP strictness is available. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleAdaptedGlobalPersistence
    (hpersist : HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  obtain ⟨e, g, a, c, he, hg, _hK1, _hK3, hdecomp⟩ :=
    exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
  have hlift := hpersist B p u hu hsocp.1 hli hgcdFree hrank h1
    ell hflat h2 h3 e g a c he hg hdecomp
  exact binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_adaptedGlobalLifts
    hB hu hsocp ell hflat h2 a c hlift

/-- The pivot-independent global endpoint closes residual rank three when
paired with the existing faithful essential local condition. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedGlobalPersistence_and_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hessentialSelected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts :=
    hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
      hessential
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleAdaptedGlobalPersistence
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · exact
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

theorem gcdFreeRankResolution_three_of_binarySocleAdaptedGlobalPersistence_and_essentialVisibleGoodLocalRelation
    (hbinary : HasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleAdaptedGlobalPersistence_and_essentialVisibleGoodLocalRelation
      hbinary hessential)

/-- Final rank-three interface at the minimal pivot-free global boundary. -/
theorem gcdFreeRankResolution_three_of_binarySocleAdaptedUniversalPersistence_and_essentialVisibleGoodLocalRelation
    (hbinary :
      HasGcdFreeRankThreeBinarySocleAdaptedUniversalPersistence)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_binarySocleAdaptedGlobalPersistence_and_essentialVisibleGoodLocalRelation
    (hasGcdFreeRankThreeBinarySocleAdaptedGlobalPersistence_of_universal
      hbinary)
    hessential

/-! ## A genuine scalar-CI chart with an ambient Tor obstruction

The following data give the explicit decomposition

`(x³,x²y,x²z,xy²,y³) = x · (x²,xy,xz,y²,0)
  + (0,0,0,0,1) · y³`.

Thus the obstruction from the preceding module occurs on a genuine
quadratic--scalar CI chart with a nonzero scalar pivot.  It refutes full
pivot-restriction surjectivity on that chart.  It is not asserted to be a
counterexample to the adapted visible-cofactor condition, whose extra
local landing constraint is exactly what remains to be proved globally.
-/

def binaryFlat33CurvilinearCIe : Form 1 := variableLinearForm 0

def binaryFlat33CurvilinearCIg : Form 3 :=
  formMul (variableLinearForm 1)
    (formMul (variableLinearForm 1) (variableLinearForm 1))

def binaryFlat33CurvilinearCIa : Fin 5 → Form 2 :=
  binaryFlat33CurvilinearObstructionPivotQuadrics

def binaryFlat33CurvilinearCIc : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

def binaryFlat33CurvilinearCIFactors : Fin 5 → Form 3 :=
  fun i ↦ formMul binaryFlat33CurvilinearCIe
      (binaryFlat33CurvilinearCIa i) +
    binaryFlat33CurvilinearCIc i • binaryFlat33CurvilinearCIg

theorem binaryFlat33CurvilinearCI_decomposition (i : Fin 5) :
    binaryFlat33CurvilinearCIFactors i =
      formMul binaryFlat33CurvilinearCIe
          (binaryFlat33CurvilinearCIa i) +
        binaryFlat33CurvilinearCIc i • binaryFlat33CurvilinearCIg := by
  rfl

@[simp] theorem binaryFlat33CurvilinearCI_scalarPivot_ne_zero :
    binaryFlat33CurvilinearCIc 4 ≠ 0 := by
  change (1 : ℝ) ≠ 0
  norm_num

theorem binaryFlat33CurvilinearCI_pivotQuadrics :
    flat33ScalarPivotQuadrics binaryFlat33CurvilinearCIa
        binaryFlat33CurvilinearCIc 4 =
      binaryFlat33CurvilinearObstructionPivotQuadrics := by
  funext i
  fin_cases i <;>
    simp [flat33ScalarPivotQuadrics, binaryFlat33CurvilinearCIa,
      binaryFlat33CurvilinearCIc,
      binaryFlat33CurvilinearObstructionPivotQuadrics]

/-- Consequently the genuine scalar-CI pivot chart still has a prescribed
coefficient vector which cannot be lifted to an exact pivot relation. -/
theorem no_binaryFlat33CurvilinearCIPivotLift_of_coeff_ySq_ne_zero
    (w : Fin 5 → Form 3)
    (hySq : MvPolynomial.coeff
      (Finsupp.single (1 : Fin 2) 2) (w 3).1 ≠ 0) :
    w ∉ LinearMap.ker
      (indexedFormMulMap (b := 3)
        (flat33ScalarPivotQuadrics binaryFlat33CurvilinearCIa
          binaryFlat33CurvilinearCIc 4)) := by
  rw [binaryFlat33CurvilinearCI_pivotQuadrics]
  exact no_binaryFlat33CurvilinearObstructionPivotLift_of_coeff_ySq_ne_zero
    w hySq

/-! ## Why varying local pivots do not produce one fixed pivot

This finite countermodel records the quantifier obstruction independently
of polynomial geometry.  Two components can each have a working pivot
while no single pivot works at both.  Consequently an argument which lets
the chart depend on the component can prove the global endpoint above, but
cannot prove the earlier fixed-pivot predicate without an additional
common-chart theorem.
-/

/-- Toy local pivot relation: pivot `k` works at component `m` exactly when
it is the other element of `Fin 2`. -/
def binaryFlat33ToyLocalPivotWorks (m k : Fin 2) : Prop := k ≠ m

theorem binaryFlat33ToyLocalPivotWorks_forall_exists :
    ∀ m : Fin 2, ∃ k : Fin 2, binaryFlat33ToyLocalPivotWorks m k := by
  intro m
  fin_cases m
  · exact ⟨1, by simp [binaryFlat33ToyLocalPivotWorks]⟩
  · exact ⟨0, by simp [binaryFlat33ToyLocalPivotWorks]⟩

theorem binaryFlat33ToyLocalPivotWorks_not_exists_forall :
    ¬ ∃ k : Fin 2, ∀ m : Fin 2,
      binaryFlat33ToyLocalPivotWorks m k := by
  rintro ⟨k, hk⟩
  exact hk k rfl

end TernarySextic
