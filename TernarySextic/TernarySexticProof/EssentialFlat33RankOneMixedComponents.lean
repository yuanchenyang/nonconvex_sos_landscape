import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankOneLocalCases
import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity
import TernarySextic.TernarySexticProof.NonrealHomogeneousChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Augmented-rank-one mixed and split components

The local fat and curvilinear length-three algebras are handled in
`EssentialFlat33AugmentedRankOneLocalCases`.  A three-dimensional algebra can
also have several components.  At such a maximal ideal the maximal ideal
itself contains complementary idempotents, so neither the fat nor the
curvilinear basis hypothesis is valid.

This file isolates the remaining fixed-degree statement exactly.  First we
construct a visible local augmented relation at every maximal component,
without any regularity assumption.  At a real component, good-local-relation
noncontainment is equivalent to honest realization of one socle-localized
factor vector.  At a nonreal component it is equivalent to two honest
real classes, corresponding to a real basis `1,eta` of the complex residue.
These equivalences cover `R x dual-numbers`, `R^3`, and `R x C` without
incorrectly treating their full maximal ideals as local nilpotent ideals. -/

private def mixedAugmentedCoefficientVector
    {R : Type*} [Zero R]
    (c : Fin 5 → R) (b : Fin 2 → R) : Fin 7 → R :=
  ![c 0, c 1, c 2, c 3, c 4, b 0, b 1]

/-- Every essential augmented presentation has a factor-visible local
relation at every maximal component.  This is only residue-field linear
algebra and does not assert honest cubic realization. -/
theorem exists_visible_essentialFlat33LocalAugmentedRelation
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m := by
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
  obtain ⟨c, b, hc, hrel⟩ :=
    exists_nonzero_essentialFlat33_maximalResidueConormalRelation a s m
  choose cLift hcLift using fun i : Fin 5 ↦
    hqm (c i)
  choose bLift hbLift using fun k : Fin 2 ↦
    hqm (b k)
  let z : Fin 7 → FlatOperatorAlgebra hflat :=
    mixedAugmentedCoefficientVector cLift bLift
  have hzRows : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s z j ∈
        m.asIdeal := by
    intro j
    apply (@Ideal.Quotient.eq_zero_iff_mem
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
        (essentialFlat33AugmentedFlatRelationMap hflat a s z j)
        twoSided).mp
    change qm
      (essentialFlat33AugmentedFlatRelationMap hflat a s z j) = 0
    rw [essentialFlat33AugmentedFlatRelationMap_apply, map_sum]
    have hj := hrel j
    have hquot (x : FlatOperatorAlgebra hflat) :
        flatMaximalResidueQuotientMk hflat m x = qm x := rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_five]
    simp [z, mixedAugmentedCoefficientVector,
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
  have hzMem : z ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m z).mpr hzRows
  let zLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨z, hzMem⟩
  refine ⟨zLocal, ?_⟩
  intro hinvisible
  have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
    hflat a s m z).mp hinvisible
  apply hc
  funext i
  have hi := congrFun hzero.2 i
  change flatMaximalResidueQuotientMk hflat m
      (z (factorColumnEmbedding i)) = 0 at hi
  have hquot (x : FlatOperatorAlgebra hflat) :
      flatMaximalResidueQuotientMk hflat m x = qm x := rfl
  rw [hquot] at hi
  fin_cases i <;>
    simp [z, mixedAugmentedCoefficientVector, factorColumnEmbedding] at hi <;>
    first | exact (hcLift 0).symm.trans hi
          | exact (hcLift 1).symm.trans hi
          | exact (hcLift 2).symm.trans hi
          | exact (hcLift 3).symm.trans hi
          | exact (hcLift 4).symm.trans hi

/-! ## Exact real-residue landing -/

/-- Pointwise one-vector landing at a real component. -/
def HasEssentialFlat33RealSocleHonestLandingAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
    z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        flatCubicSyzygyClassSpace hflat u hu

/-- At a real residue the one-vector landing is not merely sufficient: it
is exactly the good-local-relation conclusion. -/
theorem essentialFlat33_realSocle_good_iff_one_honest_landing
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ↔
      HasEssentialFlat33RealSocleHonestLandingAt
        hu L hflat a s m sigma := by
  constructor
  · intro hgood
    obtain ⟨z, hzGood, hzVisible⟩ := SetLike.not_le_iff_exists.mp hgood
    refine ⟨z, hzVisible, ?_⟩
    have huniv : essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        universalFlatCubicSyzygySubmodule hflat u hu :=
      (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
        hu L hflat h2 _).mp hzGood
    have hone := huniv (1 : FlatOperatorAlgebra hflat)
    simpa only [one_mul] using hone
  · rintro ⟨z, hzVisible, hzClass⟩
    exact essentialFlat33_realSocle_good_of_one_honest_class
      hu L hflat h2 a s m sigma hsigmaSocle hreal z hzVisible hzClass

/-! ## Exact nonreal-residue landing -/

/-- `1, eta` are real coordinates on the residue field, expressed upstairs
without committing to a particular quotient-ring instance. -/
def HasTwoCoordinateRealResidue
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (m : MaximalSpectrum R) (eta : R) : Prop :=
  ∀ r : R, ∃ c₀ c₁ : ℝ,
    r - (algebraMap ℝ R c₀ + algebraMap ℝ R c₁ * eta) ∈ m.asIdeal

/-- A nonreal maximal residue admits a lift `eta` such that `1,eta` give
real coordinates on the residue field. -/
theorem exists_twoCoordinateRealResidue_of_nonreal
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    ∃ eta : FlatOperatorAlgebra hflat,
      @HasTwoCoordinateRealResidue
        (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat) m eta := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided :=
    Ideal.instIsTwoSided m.asIdeal
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  let qm := @Ideal.Quotient.mk
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  have hqm : Function.Surjective qm :=
    @Ideal.Quotient.mk_surjective
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  have hdim : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 2 :=
    finiteRealField_finrank_eq_two_of_ne_one (by
      simpa [IsNonrealFlatOperatorMaximalResidue] using hnonreal)
  obtain ⟨theta, htheta⟩ :=
    exists_not_mem_range_algebraMap_of_finrank_eq_two hdim
  obtain ⟨eta, heta⟩ := hqm theta
  refine ⟨eta, ?_⟩
  intro r
  obtain ⟨c₀, c₁, hr⟩ := exists_real_coords hdim htheta (qm r)
  refine ⟨c₀, c₁, ?_⟩
  apply (@Ideal.Quotient.eq_zero_iff_mem
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
      (r - (algebraMap ℝ (FlatOperatorAlgebra hflat) c₀ +
        algebraMap ℝ (FlatOperatorAlgebra hflat) c₁ * eta))
      twoSided).mp
  change qm (r - (algebraMap ℝ (FlatOperatorAlgebra hflat) c₀ +
    algebraMap ℝ (FlatOperatorAlgebra hflat) c₁ * eta)) = 0
  rw [map_sub, map_add, map_mul]
  change qm r - (algebraMap ℝ
    (FlatOperatorAlgebra hflat ⧸ m.asIdeal) c₀ +
      algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) c₁ * qm eta) = 0
  rw [heta]
  simpa only [Algebra.smul_def, sub_eq_zero] using hr

/-- Multiplication of a socle element factors through any chosen two-real-
coordinate presentation of its residue field. -/
theorem exists_two_real_smul_eq_mul_socle_of_residue_coordinates
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (m : MaximalSpectrum R) (sigma eta : R)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hcoords : HasTwoCoordinateRealResidue m eta)
    (r : R) :
    ∃ c₀ c₁ : ℝ,
      r * sigma = c₀ • sigma + c₁ • (eta * sigma) := by
  obtain ⟨c₀, c₁, hdiff⟩ := hcoords r
  have hzero :
      (r - (algebraMap ℝ R c₀ + algebraMap ℝ R c₁ * eta)) * sigma = 0 := by
    rw [mul_comm]
    exact Submodule.mem_annihilator.mp hsigmaSocle _ hdiff
  refine ⟨c₀, c₁, ?_⟩
  calc
    r * sigma =
        (r - (algebraMap ℝ R c₀ + algebraMap ℝ R c₁ * eta)) * sigma +
          (algebraMap ℝ R c₀ + algebraMap ℝ R c₁ * eta) * sigma := by ring
    _ = (algebraMap ℝ R c₀ + algebraMap ℝ R c₁ * eta) * sigma := by
      rw [hzero, zero_add]
    _ = c₀ • sigma + c₁ • (eta * sigma) := by
      rw [add_mul, Algebra.smul_def, Algebra.smul_def, mul_assoc]

/-- Two honest real classes suffice for universality on a socle supported
over a two-dimensional real residue field. -/
theorem mem_universalFlatCubicSyzygySubmodule_of_socle_twoClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma eta : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hcoords : @HasTwoCoordinateRealResidue
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat) m eta)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hzeroClass : (fun i ↦ sigma * c i) ∈
      flatCubicSyzygyClassSpace hflat u hu)
    (hetaClass : (fun i ↦ eta * (sigma * c i)) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    (fun i ↦ sigma * c i) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  intro r
  obtain ⟨c₀, c₁, hr⟩ :=
    @exists_two_real_smul_eq_mul_socle_of_residue_coordinates
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      m sigma eta hsigmaSocle hcoords r
  have hsum := (flatCubicSyzygyClassSpace hflat u hu).add_mem
    ((flatCubicSyzygyClassSpace hflat u hu).smul_mem c₀ hzeroClass)
    ((flatCubicSyzygyClassSpace hflat u hu).smul_mem c₁ hetaClass)
  have heq : (fun i ↦ r * (sigma * c i)) =
      c₀ • (fun i ↦ sigma * c i) +
        c₁ • (fun i ↦ eta * (sigma * c i)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    calc
      r * (sigma * c i) = (r * sigma) * c i := (mul_assoc _ _ _).symm
      _ = (c₀ • sigma + c₁ • (eta * sigma)) * c i := by rw [hr]
      _ = c₀ • (sigma * c i) + c₁ • (eta * (sigma * c i)) := by
        simp only [Algebra.smul_def]
        noncomm_ring
  rw [heq]
  exact hsum

/-- Pointwise two-vector landing at a two-dimensional real residue.  The
second vector is forced to be the `eta`-multiple of the first, so this is
the precise fixed-degree landing left by the nonreal split component. -/
def HasEssentialFlat33TwoClassSocleHonestLandingAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma eta : FlatOperatorAlgebra hflat) : Prop :=
  ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
    z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        flatCubicSyzygyClassSpace hflat u hu ∧
      (fun i ↦ eta *
        essentialFlat33AugmentedFactorPart (sigma • z.1) i) ∈
        flatCubicSyzygyClassSpace hflat u hu

/-- For a residue with real coordinates `1,eta`, the good-local-relation
conclusion is equivalent to the exact two-class honest landing above. -/
theorem essentialFlat33_twoCoordinateSocle_good_iff_two_honest_landings
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma eta : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hcoords : @HasTwoCoordinateRealResidue
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat) m eta) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ↔
      HasEssentialFlat33TwoClassSocleHonestLandingAt
        hu L hflat a s m sigma eta := by
  constructor
  · intro hgood
    obtain ⟨z, hzGood, hzVisible⟩ := SetLike.not_le_iff_exists.mp hgood
    have huniv : essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        universalFlatCubicSyzygySubmodule hflat u hu :=
      (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
        hu L hflat h2 _).mp hzGood
    exact ⟨z, hzVisible, huniv 1, huniv eta⟩
  · rintro ⟨z, hzVisible, hzClass, hzEtaClass⟩
    apply SetLike.not_le_iff_exists.mpr
    refine ⟨z, ?_, hzVisible⟩
    apply (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
      hu L hflat h2 _).mpr
    apply mem_universalFlatCubicSyzygySubmodule_of_socle_twoClasses
      hu L hflat m sigma eta hsigmaSocle hcoords
      (essentialFlat33AugmentedFactorPart z.1)
    · simpa [essentialFlat33AugmentedFactorPart, Pi.smul_apply,
        smul_eq_mul] using hzClass
    · simpa [essentialFlat33AugmentedFactorPart, Pi.smul_apply,
        smul_eq_mul] using hzEtaClass

/-- At a nonreal residue there is no additional algebraic-coordinate
premise: the sole remaining statement is simultaneous honest landing of a
socle-localized class and its nonreal residue multiple. -/
theorem essentialFlat33_nonrealSocle_good_iff_exists_two_honest_landings
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ↔
      ∃ eta : FlatOperatorAlgebra hflat,
        @HasTwoCoordinateRealResidue
          (FlatOperatorAlgebra hflat)
          (instCommRingFlatOperatorAlgebra hflat)
          (instAlgebraFlatOperatorAlgebra hflat) m eta ∧
        HasEssentialFlat33TwoClassSocleHonestLandingAt
          hu L hflat a s m sigma eta := by
  constructor
  · intro hgood
    obtain ⟨eta, heta⟩ :=
      exists_twoCoordinateRealResidue_of_nonreal m hnonreal
    refine ⟨eta, heta, ?_⟩
    exact (essentialFlat33_twoCoordinateSocle_good_iff_two_honest_landings
      hu L hflat h2 a s m sigma eta hsigmaSocle heta).mp hgood
  · rintro ⟨eta, heta, hlanding⟩
    exact (essentialFlat33_twoCoordinateSocle_good_iff_two_honest_landings
      hu L hflat h2 a s m sigma eta hsigmaSocle heta).mpr hlanding

end TernarySextic
