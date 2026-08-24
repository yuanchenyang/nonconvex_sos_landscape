import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCubicKernelPersistence
import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuadraticCorrection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The socle-selected scalar-pivot correction

The full degree-five correction for all relations of the four pivot
quadrics is substantially stronger than the binary rank-three argument
needs.  This file isolates the exact finite family occurring in the
socle-selected proof.  For each maximal component, socle element, and one
of the three fixed flat-algebra basis multipliers, only one prescribed
coefficient vector has to be corrected.

The two formulations below are equivalent:

* directly lift the prescribed flat vector to an exact cubic relation of
  the pivot quadrics;
* start with any cubic coefficient lift and cancel its degree-five product
  by coefficients invisible in the flat algebra.

The pointwise scalar-pivot conversion then turns such a relation into an
honest cubic syzygy of the original five factor cubics. -/

/-- Exact pivot-quadratic lifts of precisely the three basis multiples of
each selected local socle class. -/
def HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (_hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
    ∀ j : Fin 3,
      ∃ w : Fin 5 → Form 3,
        w ∈ LinearMap.ker
            (indexedFormMulMap (b := 3)
              (flat33ScalarPivotQuadrics a c k)) ∧
          flatRhoThreeVector hflat w = fun i ↦
            flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
              leftMulVector sigma
                (binaryFlat33SelectedLocalCofactorRelation
                  hflat a c m) i

/-- Equivalent correction form: every arbitrary coefficient lift of a
selected basis multiple can have its pivot-quadratic product reproduced by
flat-invisible cubic coefficients. -/
def HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (_hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
    ∀ (j : Fin 3) (w : Fin 5 → Form 3),
      flatRhoThreeVector hflat w = (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          leftMulVector sigma
            (binaryFlat33SelectedLocalCofactorRelation hflat a c m) i) →
      ∃ z : Fin 5 → Form 3,
        flatRhoThreeVector hflat z = 0 ∧
          indexedFormMulMap (b := 3)
              (flat33ScalarPivotQuadrics a c k) z =
            indexedFormMulMap (b := 3)
              (flat33ScalarPivotQuadrics a c k) w

/-- The selected correction produces exact pivot-quadratic lifts by
subtracting the invisible correction from an arbitrary surjective lift. -/
theorem binaryFlat33_socleSelectedPivotCubicFinBasisLifts_of_correction
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5)
    (hcorrect : HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
      hu ell hflat h2 a c k) :
    HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k := by
  intro m sigma hsigma hsigmaSocle j
  let d : Fin 5 → FlatOperatorAlgebra hflat := fun i ↦
    flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
      leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) i
  choose w hw using fun i : Fin 5 ↦ flatRhoThree_surjective hflat (d i)
  have hwRho : flatRhoThreeVector hflat w = d := by
    funext i
    exact hw i
  obtain ⟨z, hzRho, hzProduct⟩ :=
    hcorrect m sigma hsigma hsigmaSocle j w hwRho
  refine ⟨w - z, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    rw [map_sub, hzProduct, sub_self]
  · rw [map_sub, hwRho, hzRho, sub_zero]

/-- Conversely, exact selected lifts correct every arbitrary lift with the
same flat coefficient vector. -/
theorem binaryFlat33_socleSelectedPivotCorrection_of_cubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5)
    (hlift : HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k) :
    HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
      hu ell hflat h2 a c k := by
  intro m sigma hsigma hsigmaSocle j w hwRho
  obtain ⟨v, hvKernel, hvRho⟩ := hlift m sigma hsigma hsigmaSocle j
  refine ⟨w - v, ?_, ?_⟩
  · rw [map_sub, hwRho, hvRho, sub_self]
  · rw [map_sub, LinearMap.mem_ker.mp hvKernel, sub_zero]

/-- The correction and exact-lift formulations are genuinely equivalent;
neither quantifies over unrelated flat quadratic relations. -/
theorem binaryFlat33_socleSelectedPivotCorrection_iff_cubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) :
    HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
        hu ell hflat h2 a c k ↔
      HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
        hu ell hflat h2 a c k := by
  constructor
  · exact binaryFlat33_socleSelectedPivotCubicFinBasisLifts_of_correction
      hu ell hflat h2 a c k
  · exact binaryFlat33_socleSelectedPivotCorrection_of_cubicFinBasisLifts
      hu ell hflat h2 a c k

/-- Selected pivot lifts give the universal selected socle class.  The
only polynomial step is the pointwise scalar-pivot conversion; universality
then follows from the three-element real basis of the flat algebra. -/
theorem binaryFlat33_socleSelectedCubicRestrictionLifts_of_pivotFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : HasBinaryFlat33SocleSelectedPivotCubicFinBasisLifts
      hu ell hflat h2 a c k) :
    HasBinaryFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a c := by
  intro m sigma hsigma hsigmaSocle
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hzLocal := binaryFlat33SelectedLocalCofactorRelation_visible
    hflat a c m
  have hd : leftMulVector sigma z ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    have hsigmaZ : sigma • z ∈
        LinearMap.ker (flat33CofactorRelationMap a c) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle
          z hzLocal.1
    simpa only [Pi.smul_apply, smul_eq_mul] using hsigmaZ
  apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
    hu ell hflat
    (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
    (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
  intro j
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  let d : Fin 5 → FlatOperatorAlgebra hflat := fun i ↦ r *
    leftMulVector sigma z i
  have hrd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c) :=
    (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem r hd
  obtain ⟨w, hwKernel, hwRho⟩ :=
    hlift m sigma hsigma hsigmaSocle j
  obtain ⟨v, hvKernel, hvRho⟩ :=
    exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
      hu ell hflat e g a c hdecomp k hk d hrd w
        (LinearMap.mem_ker.mp hwKernel) hwRho
  exact ⟨v, hvKernel, hvRho⟩

/-- In the nonreduced branch used by the Hessian argument, a single exact
pivot-quadratic lift is enough.  Square-zero forces the supporting residue
to be real, so the one honest socle class is automatically universal.  This
is the sharp curvilinear/fat-point target; it has no three-basis or global
quadratic-kernel hypothesis. -/
theorem binaryFlat33_selectedSocle_mem_universal_of_squareZero_pivotLift
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (w : Fin 5 → Form 3)
    (hwKernel : w ∈ LinearMap.ker
      (indexedFormMulMap (b := 3)
        (flat33ScalarPivotQuadrics a c k)))
    (hwRho : flatRhoThreeVector hflat w =
      leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m)) :
    leftMulVector sigma
        (binaryFlat33SelectedLocalCofactorRelation hflat a c m) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hzLocal := binaryFlat33SelectedLocalCofactorRelation_visible
    hflat a c m
  have hd : leftMulVector sigma z ∈
      LinearMap.ker (flat33CofactorRelationMap a c) := by
    have hsigmaZ : sigma • z ∈
        LinearMap.ker (flat33CofactorRelationMap a c) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle
          z hzLocal.1
    simpa only [Pi.smul_apply, smul_eq_mul] using hsigmaZ
  obtain ⟨v, hvKernel, hvRho⟩ :=
    exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
      hu ell hflat e g a c hdecomp k hk (leftMulVector sigma z) hd w
        (LinearMap.mem_ker.mp hwKernel) hwRho
  have hzClass : leftMulVector sigma z ∈
      flatCubicSyzygyClassSpace hflat u hu := ⟨v, hvKernel, hvRho⟩
  exact binaryFlat33_selectedSocle_mem_universal_of_squareZero_oneClass
    hu ell hflat h2 a c m sigma hsigma hsigmaSocle hsigmaSq hzClass

/-- The selected pivot correction therefore implies the existing selected
cofactor-product endpoint. -/
theorem binaryFlat33_socleSelectedCofactorProductUpgrade_of_pivotCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hcorrect : HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
      hu ell hflat h2 a c k) :
    HasBinaryFlat33SocleSelectedCofactorProductUpgrade
      hu ell hflat h2 a c := by
  apply binaryFlat33_socleSelectedCofactorProductUpgrade_of_selectedLifts
    hu ell hflat h2 a c
  apply binaryFlat33_socleSelectedCubicRestrictionLifts_of_pivotFinBasisLifts
    hu ell hflat h2 e g a c hdecomp k hk
  exact
    binaryFlat33_socleSelectedPivotCubicFinBasisLifts_of_correction
      hu ell hflat h2 a c k hcorrect

/-! ## Rank-level boundary -/

/-- The remaining binary rank-three assertion in scalar-pivot form.  It
asks for a correction only on the selected socle fibers and permits the
nonzero scalar pivot to depend on the displayed `(1,3)` presentation. -/
def HasGcdFreeRankThreeBinarySocleSelectedPivotCorrection : Prop :=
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
      ∃ k : Fin 5, c k ≠ 0 ∧
        HasBinaryFlat33SocleSelectedPivotDegreeFiveCorrection
          hu ell hflat h2 a c k

/-- The scalar-pivot correction is strictly targeted but still supplies
the existing rank-level selected product theorem. -/
theorem hasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade_of_pivotCorrection
    (hcorrect :
      HasGcdFreeRankThreeBinarySocleSelectedPivotCorrection) :
    HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hdecomp
  obtain ⟨k, hk, hlocal⟩ := hcorrect B p u hu hfocp hli hgcdFree
    hrank h1 ell hflat h2 h3 e g a c he hg hdecomp
  exact binaryFlat33_socleSelectedCofactorProductUpgrade_of_pivotCorrection
    hu ell hflat h2 e g a c hdecomp k hk hlocal

end TernarySextic
