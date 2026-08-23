import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedMinorSyzygies
import TernarySextic.TernarySexticProof.EssentialFlat33OneLocalizedCubicSyzygyLift
import TernarySextic.TernarySexticProof.FlatReducedArtinianSplitting
import TernarySextic.TernarySexticProof.LocalSocleRelation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The fixed-degree restriction-surjectivity boundary in essential `(3,3)`

The geometric regularity argument in blueprint Lemma 3.2 has two logically
separate parts.  The local conormal count gives a nonzero relation among the
five factor columns modulo the two Hilbert--Burch columns.  Regularity then
lifts a relation on the length-three scheme to an honest polynomial syzygy.

This file records a convenient stronger fixed-degree statement.  The
augmented `3 x 7` matrix is first interpreted over the flat operator algebra.
The restriction-surjectivity predicate says that the first five coordinates
of every algebra-valued augmented relation have an honest degree-three
polynomial representative.  Since its kernel is an algebra submodule, this
single statement also supplies all three multiplier lifts required by
`HasEssentialFlat33OneLocalCubicFinBasisLifts`.

The augmented kernel presents conormal relations of `Z`; it can be larger
than the restriction of the actual syzygy sheaf of the base ideal because
`I_X / I_Z I_X → I_Z / I_Z^2` need not be injective.  Thus the all-relations
predicate below is a useful sufficient diagnostic, not the sharp formal
translation of Lemma 3.2.  The sharp socle-selected statement is isolated in
`EssentialFlat33SocleSelectedCubicRestriction`.

The bridge theorem assumes split maximal components.  This is intentional:
in the blueprint, nonreduced components are eliminated first with a
socle-supported exact syzygy, and only then are component projectors used.
Thus the theorem below isolates exactly the regularity input which remains
after that first step, rather than silently strengthening it to a claim about
arbitrary nonreduced flat algebras. -/

/-- The augmented Hilbert--Burch row map after restriction to the flat
operator algebra. -/
def essentialFlat33AugmentedFlatRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    (Fin 7 → FlatOperatorAlgebra hflat) →ₗ[FlatOperatorAlgebra hflat]
      (Fin 3 → FlatOperatorAlgebra hflat) where
  toFun c j := ∑ i : Fin 7, c i *
    flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j)
  map_add' := by
    intro c d
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext j
    change (∑ i : Fin 7, (r * c i) *
      flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j)) =
        r * (∑ i : Fin 7, c i *
          flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

@[simp] theorem essentialFlat33AugmentedFlatRelationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (c : Fin 7 → FlatOperatorAlgebra hflat) (j : Fin 3) :
    essentialFlat33AugmentedFlatRelationMap hflat a s c j =
      ∑ i : Fin 7, c i *
        flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j) :=
  rfl

/-- Projection from an augmented coefficient vector to its five factor
coordinates. -/
def essentialFlat33AugmentedFactorPart
    {R : Type*} [Semiring R] :
    (Fin 7 → R) →ₗ[R] (Fin 5 → R) where
  toFun c i := c (factorColumnEmbedding i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Strong all-relations restriction predicate.  Every relation of the
augmented conormal matrix over the length-three coordinate algebra is the
restriction of an honest cubic-coefficient factor syzygy. -/
def HasEssentialFlat33CubicRestrictionSurjectivity
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ k : Fin 7 → FlatOperatorAlgebra hflat,
    k ∈ LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) →
      essentialFlat33AugmentedFactorPart k ∈
        flatCubicSyzygyClassSpace hflat u hu

/-! ## An explicit degree-six correction obstruction -/

/-- Generic fixed-degree lifting criterion.  A prescribed subspace `U` of
coefficient restrictions is hit by exact relations precisely when every
degree-six value of a lift of `U` can be cancelled by a coefficient vector
whose restriction vanishes. -/
theorem submodule_le_map_ker_iff_comap_map_le_kernel_map
    {F V Q W : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup Q] [Module F Q]
    [AddCommGroup W] [Module F W]
    (E : V →ₗ[F] Q) (hE : Function.Surjective E)
    (T : V →ₗ[F] W) (U : Submodule F Q) :
    U ≤ (LinearMap.ker T).map E ↔
      (U.comap E).map T ≤ (LinearMap.ker E).map T := by
  constructor
  · intro hhit
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hzT, hzE⟩ := hhit hv
    refine ⟨v - z, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, hzE, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp hzT, sub_zero]
  · intro hcorrect d hd
    obtain ⟨v, rfl⟩ := hE d
    have hTv : T v ∈ (U.comap E).map T := ⟨v, hd, rfl⟩
    obtain ⟨w, hwE, hwT⟩ := hcorrect hTv
    refine ⟨v - w, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, hwT, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp hwE, sub_zero]

/-- The first-five-coordinate projection, viewed only as a real linear map. -/
def essentialFlat33AugmentedFactorPartReal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    (Fin 7 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 5 → FlatOperatorAlgebra hflat) where
  toFun := essentialFlat33AugmentedFactorPart
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The real vector space of first-five-coordinate restrictions of exact
augmented flat relations.  Its source and target have dimensions `21` and
`15`, respectively, in the rank-three flat case. -/
def essentialFlat33AugmentedFactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  ((LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).restrictScalars
        ℝ).map
    (essentialFlat33AugmentedFactorPartReal hflat)

/-- Honest finite-dimensional form of the regularity input.  For cubic
coefficient lifts whose flat restrictions satisfy the augmented conormal
relation, their degree-six factor products must be cancellable by cubic
coefficients vanishing on the flat scheme. -/
def HasEssentialFlat33CubicDegreeSixRelationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ((essentialFlat33AugmentedFactorRelationSpace hflat a s).comap
      (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ≤
    (LinearMap.ker (flatRhoThreeVector hflat)).map
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))

/-- The restriction-surjectivity predicate is exactly the explicit
degree-six correction inclusion above.  This is the fixed-degree linear
algebra statement to be proved from `length X ≤ 5` and `reg I_X ≤ 3`. -/
theorem essentialFlat33_cubicRestrictionSurjectivity_iff_degreeSixRelationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33CubicRestrictionSurjectivity hu ell hflat a s ↔
      HasEssentialFlat33CubicDegreeSixRelationCorrection
        hu ell hflat a s := by
  let E := flatRhoThreeVector hflat
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let U := essentialFlat33AugmentedFactorRelationSpace hflat a s
  have hE : Function.Surjective E :=
    flatRhoThreeVector_surjective hflat
  have hgeneric :=
    submodule_le_map_ker_iff_comap_map_le_kernel_map E hE T U
  change (HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s) ↔
    (U.comap E).map T ≤ (LinearMap.ker E).map T
  constructor
  · intro hregular
    apply hgeneric.mp
    intro _ hd
    obtain ⟨k, hk, rfl⟩ := hd
    exact hregular k hk
  · intro hcorrect
    have hspace : U ≤ (LinearMap.ker T).map E := hgeneric.mpr hcorrect
    intro k hk
    apply hspace
    exact ⟨k, hk, rfl⟩

/-- Because the vanishing-restriction correction image is automatically
contained in the image of all lifts of augmented relations, the missing
inclusion is equivalent to one equality of finite real dimensions. -/
theorem essentialFlat33_cubicDegreeSixRelationCorrection_iff_finrank_eq
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33CubicDegreeSixRelationCorrection hu ell hflat a s ↔
      Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))) =
        Module.finrank ℝ
          (((essentialFlat33AugmentedFactorRelationSpace hflat a s).comap
            (flatRhoThreeVector hflat)).map
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))) := by
  let E := flatRhoThreeVector hflat
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let U := essentialFlat33AugmentedFactorRelationSpace hflat a s
  have hker : LinearMap.ker E ≤ U.comap E := by
    intro v hv
    change E v ∈ U
    rw [LinearMap.mem_ker.mp hv]
    exact U.zero_mem
  have hle : (LinearMap.ker E).map T ≤ (U.comap E).map T :=
    Submodule.map_mono hker
  constructor
  · intro hcorrect
    have heq : (LinearMap.ker E).map T = (U.comap E).map T :=
      le_antisymm hle hcorrect
    rw [heq]
  · intro hdim
    have heq : (LinearMap.ker E).map T = (U.comap E).map T :=
      Submodule.eq_of_le_of_finrank_eq hle hdim
    exact heq.symm.le

/-- Idempotent direct-factor correction for an arbitrary finite matrix.
This is the general form of the range-fiber correction used in the binary
files: `(1-e) c` is exact and has the same selected residue as `c`. -/
theorem exists_exact_fin_kernel_same_residue_of_idempotentGenerator
    {R : Type*} [CommRing R]
    {n q : ℕ}
    (T : (Fin n → R) →ₗ[R] (Fin q → R))
    (m : MaximalSpectrum R) (e : R)
    (he : IsIdempotentElem e)
    (hm : m.asIdeal = R ∙ e)
    (c : Fin n → R)
    (hc : ∀ j : Fin q, T c j ∈ m.asIdeal) :
    ∃ k : Fin n → R,
      T k = 0 ∧ ∀ i : Fin n,
        Ideal.Quotient.mk m.asIdeal (k i) =
          Ideal.Quotient.mk m.asIdeal (c i) := by
  have hem : e ∈ m.asIdeal := by
    rw [hm]
    exact Submodule.mem_span_singleton_self e
  refine ⟨(1 - e) • c, ?_, ?_⟩
  · rw [map_smul]
    funext j
    change (1 - e) * T c j = 0
    have hcSpan : T c j ∈ R ∙ e := by
      rw [← hm]
      exact hc j
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcSpan
    rw [← hr]
    calc
      (1 - e) * (r * e) = r * ((1 - e) * e) := by ac_rfl
      _ = r * 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      _ = 0 := mul_zero r
  · intro i
    change Ideal.Quotient.mk m.asIdeal ((1 - e) * c i) =
      Ideal.Quotient.mk m.asIdeal (c i)
    apply (Submodule.Quotient.eq m.asIdeal).2
    have hdiff : (1 - e) * c i - c i = -(e * c i) := by ring
    rw [hdiff]
    exact m.asIdeal.neg_mem (m.asIdeal.mul_mem_right (c i) hem)

private def essentialFlat33AugmentedCoefficientVector
    {R : Type*} [Zero R]
    (c : Fin 5 → R) (b : Fin 2 → R) : Fin 7 → R :=
  ![c 0, c 1, c 2, c 3, c 4, b 0, b 1]

@[simp] private theorem essentialFlat33AugmentedFactorPart_coefficientVector
    {R : Type*} [Semiring R]
    (c : Fin 5 → R) (b : Fin 2 → R) :
    essentialFlat33AugmentedFactorPart
        (essentialFlat33AugmentedCoefficientVector c b) = c := by
  funext i
  fin_cases i <;> rfl

/-! ## Minimal ideals and maximal socles -/

/-- Every nonzero ideal in a commutative Artinian ring contains a nonzero
element annihilated by some maximal ideal.  Choose a minimal nonzero
submodule of the ideal; it is simple, so its annihilator is maximal. -/
theorem exists_nonzero_mem_ideal_maximalSocle_of_artinian
    {R : Type*} [CommRing R] [IsArtinianRing R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ (m : MaximalSpectrum R) (sigma : R),
      sigma ≠ 0 ∧ sigma ∈ I ∧ sigma ∈ m.asIdeal.annihilator := by
  letI : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  let S : Set (Submodule R I) := {J | J ≠ ⊥}
  have hS : S.Nonempty := ⟨⊤, by simp [S]⟩
  obtain ⟨J, hJne, hJmin⟩ := IsArtinian.set_has_minimal S hS
  have hJAtom : IsAtom J := by
    rw [isAtom_iff_le_of_ge]
    refine ⟨hJne, ?_⟩
    intro K hKne hKle
    by_contra hnot
    apply hJmin K hKne
    apply lt_of_le_of_ne hKle
    intro hEq
    apply hnot
    rw [hEq]
  letI : Nontrivial J := Submodule.nontrivial_iff_ne_bot.mpr hJne
  letI : IsSimpleModule R J := isSimpleModule_iff_isAtom.mpr hJAtom
  obtain ⟨sigmaJ, hsigmaJ⟩ := exists_ne (0 : J)
  let m : MaximalSpectrum R :=
    ⟨Module.annihilator R J, IsSimpleModule.annihilator_isMaximal⟩
  let sigma : R := ((sigmaJ : J) : I)
  have hsigma : sigma ≠ 0 := by
    intro hz
    apply hsigmaJ
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  have hsigmaI : sigma ∈ I := sigmaJ.1.2
  have hsigmaSocle : sigma ∈ m.asIdeal.annihilator := by
    apply Submodule.mem_annihilator.mpr
    intro x hx
    have hxJ : x • sigmaJ = 0 :=
      (Module.mem_annihilator.mp hx) sigmaJ
    have hxVal := congrArg (fun y : J ↦ (((y : J) : I) : R)) hxJ
    simpa [sigma, smul_eq_mul, mul_comm] using hxVal
  exact ⟨m, sigma, hsigma, hsigmaI, hsigmaSocle⟩

/-- The genuine local-socle part of blueprint Lemma 3.2.  A nonzero element
annihilating the selected maximal ideal turns the residue conormal relation
into an exact augmented relation.  Fixed-degree restriction surjectivity then
turns its first five coordinates into a nonzero honest cubic syzygy class. -/
theorem exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_restrictionSurjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector sigma c ≠ 0 ∧
        leftMulVector sigma c ∈
          flatCubicSyzygyClassSpace hflat u hu := by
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
    essentialFlat33AugmentedCoefficientVector cLift bLift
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
    simp [z, essentialFlat33AugmentedCoefficientVector,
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
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzInvisible
  let d : Fin 5 → FlatOperatorAlgebra hflat :=
    essentialFlat33AugmentedFactorPart (sigma • z)
  have hdClass : d ∈ flatCubicSyzygyClassSpace hflat u hu :=
    hregular (sigma • z) hsigmaZ
  have hcLiftVisible :
      (fun i : Fin 5 ↦ qm (cLift i)) ≠ 0 := by
    intro hzero
    apply hcne
    funext i
    exact (hcLift i).symm.trans (congrFun hzero i)
  have hmul := leftMulVector_ne_zero_of_maximalResidue_ne_zero
    m sigma hsigma hsigmaSocle cLift (by
      simpa only [qm] using hcLiftVisible)
  have hdEq : d = leftMulVector sigma cLift := by
    funext i
    fin_cases i <;> rfl
  refine ⟨cLift, hmul, ?_⟩
  rw [← hdEq]
  exact hdClass

/-- Forgetting the explicit socle-multiple presentation gives a nonzero
honest cubic syzygy class. -/
theorem exists_nonzero_flatCubicSyzygyClass_of_maximalSocle_and_restrictionSurjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat,
      d ≠ 0 ∧ d ∈ flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨c, hcne, hc⟩ :=
    exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_restrictionSurjective
      hu ell hflat a s hregular m sigma hsigma hsigmaSocle
  exact ⟨leftMulVector sigma c, hcne, hc⟩

/-- The SOCP Hessian inequality and the fixed-degree restriction theorem
eliminate the nilradical.  This is the first, nonreduced stage of blueprint
Lemma 3.2: a minimal ideal in the nilradical supplies a maximal-socle scalar,
and the local conormal relation supplies the forbidden nonzero exact class. -/
theorem flatOperator_nilradical_eq_bot_of_essentialFlat33_restrictionSurjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s) :
    nilradical (FlatOperatorAlgebra hflat) = ⊥ := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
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
    exists_nonzero_maximalSocleMul_flatCubicSyzygyClass_of_restrictionSurjective
      hu ell hflat a s hregular m sigma hsigma hsigmaSocle
  have hzero := idealSocle_smul_eq_zero_of_mem_flatCubicSyzygyClass
    hB hu hsocp ell hflat m.asIdeal sigma hsigmaM hsigmaSocle c hcClass
  exact hcne hzero

/-- Split maximal components plus the fixed-degree restriction-surjectivity
statement supply the blueprint's three explicit local multiplier lifts. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_of_split_and_restrictionSurjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat))
    (hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  intro m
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
  choose cLift hcLift using fun i : Fin 5 ↦
    hqm (c i)
  choose bLift hbLift using fun k : Fin 2 ↦
    hqm (b k)
  let z : Fin 7 → FlatOperatorAlgebra hflat :=
    essentialFlat33AugmentedCoefficientVector cLift bLift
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
    simp [z, essentialFlat33AugmentedCoefficientVector,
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
  obtain ⟨e, he, hm⟩ := hsplit m
  obtain ⟨k, hk, hkResidue⟩ :=
    exists_exact_fin_kernel_same_residue_of_idempotentGenerator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m e he hm z hzInvisible
  let d : Fin 5 → FlatOperatorAlgebra hflat :=
    essentialFlat33AugmentedFactorPart k
  have hdResidue : maximalResidueVector m d = c := by
    calc
      maximalResidueVector m d =
          maximalResidueVector m
            (essentialFlat33AugmentedFactorPart z) := by
        funext i
        exact hkResidue (factorColumnEmbedding i)
      _ = maximalResidueVector m cLift := by
        rw [essentialFlat33AugmentedFactorPart_coefficientVector]
      _ = c := by
        funext i
        exact hcLift i
  refine ⟨d, ?_, ?_⟩
  · rw [hdResidue]
    exact hcne
  · intro j
    let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
    have hrk : r • k ∈ LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) := by
      rw [LinearMap.mem_ker, map_smul]
      calc
        r • essentialFlat33AugmentedFlatRelationMap hflat a s k =
            r • 0 := congrArg (fun x ↦ r • x) hk
        _ = 0 := smul_zero r
    have hclass := hregular (r • k) hrk
    change (fun i ↦ r * d i) ∈
      flatCubicSyzygyClassSpace hflat u hu at hclass
    obtain ⟨f, hfker, hfrho⟩ := hclass
    exact ⟨f, hfker, hfrho⟩

/-- Complete two-stage blueprint bridge at an SOCP.  Restriction
surjectivity first kills the nilradical by the maximal-socle argument, the
resulting reduced Artinian algebra splits into residue-field components, and
idempotent correction then supplies the three explicit multiplier lifts. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_of_socp_and_restrictionSurjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s) :
    HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  have hnil :=
    flatOperator_nilradical_eq_bot_of_essentialFlat33_restrictionSurjective
      hB hu hsocp ell hflat a s hregular
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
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
  exact
    essentialFlat33_oneLocalCubicFinBasisLifts_of_split_and_restrictionSurjective
      hu ell hflat h2 a s hsplit hregular

/-! ## Rank-level essential endpoint -/

/-- Strong rank-level diagnostic: every augmented conormal relation lifts.
The blueprint needs only the smaller socle-selected rank-level predicate
defined in `EssentialFlat33SocleSelectedCubicRestriction`. -/
def HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity : Prop :=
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
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      HasEssentialFlat33CubicRestrictionSurjectivity
        hu ell hflat a s

/-- The missing regularity theorem, once supplied, closes the complete
SOCP-driven essential `(3,3)` lifting chain for the canonical
Hilbert--Burch presentation. -/
theorem essentialFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeRestrictionTheorem
    (hrestriction :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity)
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
  obtain ⟨s, _hsLI, hsrel, _hminors⟩ :=
    exists_hilbertBurchMinors33_of_flat_hilbert
      (residualFunctional B p u) h1 h2 h3
  have hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact hsrel k
  have hregular : HasEssentialFlat33CubicRestrictionSurjectivity
      hu ell hflat a s :=
    hrestriction B p u hu hsocp.1 hli hgcdFree hrank h1
      ell hflat h2 h3 a s ha hs
  exact
    essentialFlat33_oneLocalCubicFinBasisLifts_of_socp_and_restrictionSurjective
      hB hu hsocp ell hflat h2 a s hregular

/-- Consequently the sole regularity theorem supplies the faithful
nonzero-universal-residue endpoint used by the rank-three interpolation
argument. -/
theorem essentialFlat33_nonzeroUniversalResidues_of_gcdFreeRestrictionTheorem
    (hrestriction :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity)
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
  apply
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_oneLocalCubicFinBasisLifts
      hu ell hflat h2
  exact
    essentialFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeRestrictionTheorem
      hrestriction hB hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat

/-! ## Complete residual rank-three boundary -/

/-- The blueprint-faithful rank-three interpolation boundary.  In the
binary Hilbert branch the assumed local cubic lift is equivalent to a
nonzero honest universal residue.  In the essential `(3,3)` branch the one
fixed-degree restriction-surjectivity theorem first kills the nilradical
and then supplies the same residue endpoint.  SOCP strictness upgrades both
branchwise nonzero residues to the nonisotropic residues used by flat
interpolation. -/
theorem gcdFreeRankFlatInterpolation_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity) :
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
        essentialFlat33_nonzeroUniversalResidues_of_gcdFreeRestrictionTheorem
          hessential hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

/-- Sharp residual rank-three resolution boundary: binary cubic local lifts
plus the single genuine essential degree-three restriction-surjectivity
statement. -/
theorem gcdFreeRankResolution_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
    (hbinary : HasGcdFreeRankThreeBinaryOneLocalCubicFinBasisLifts)
    (hessential :
      HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binaryOneLocalCubicFinBasisLifts_and_essentialCubicRestrictionSurjectivity
      hbinary hessential)

end TernarySextic
