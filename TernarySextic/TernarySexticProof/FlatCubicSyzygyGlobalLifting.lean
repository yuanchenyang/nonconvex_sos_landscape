import TernarySextic.TernarySexticProof.BinaryFlatRangeFiberUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # A finite-dimensional substitute for global syzygy regularity

The geometric proof lifts prescribed local coefficient classes using
regularity of a syzygy sheaf.  For the fixed degrees needed here, the same
obstruction can be stated entirely in linear algebra.  Given a product map
`T` and a coefficient restriction map `E`, exact relations map onto every
restricted coefficient vector precisely when every value of `T` can be
cancelled by a vector in `ker E`.

The specialization below uses `T = indexedFormMulMap u` in degree six and
`E = flatRhoThreeVector`.  It is deliberately stronger than the
socle-localized conclusion of the blueprint, but is a concrete, directly
checkable replacement requiring no sheaf or regularity API. -/

/-- A correction problem is exactly equality of two kernel images.  The
submodule `S` records the allowed corrections, while `E` records the
condition imposed on the original vector. -/
theorem forall_ker_exists_same_image_iff_map_eq
    {F V Q W : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup Q] [Module F Q]
    [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) (E : V →ₗ[F] Q)
    (S : Submodule F V) (hS : S ≤ LinearMap.ker E) :
    (∀ v : V, E v = 0 →
      ∃ z : V, z ∈ S ∧ T z = T v) ↔
      S.map T = (LinearMap.ker E).map T := by
  constructor
  · intro hcorrect
    apply le_antisymm
    · exact Submodule.map_mono hS
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hzS, hzT⟩ := hcorrect v (LinearMap.mem_ker.mp hv)
      exact ⟨z, hzS, hzT⟩
  · intro heq v hv
    have hTv : T v ∈ (LinearMap.ker E).map T :=
      ⟨v, LinearMap.mem_ker.mpr hv, rfl⟩
    rw [← heq] at hTv
    obtain ⟨z, hzS, hzT⟩ := hTv
    exact ⟨z, hzS, hzT⟩

/-- In finite dimension, the same correction problem is a single dimension
equality, since the allowed-correction image is always contained in the
full constrained image. -/
theorem forall_ker_exists_same_image_iff_finrank_eq
    {F V Q W : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup Q] [Module F Q]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F W]
    (T : V →ₗ[F] W) (E : V →ₗ[F] Q)
    (S : Submodule F V) (hS : S ≤ LinearMap.ker E) :
    (∀ v : V, E v = 0 →
      ∃ z : V, z ∈ S ∧ T z = T v) ↔
      Module.finrank F (S.map T) =
        Module.finrank F ((LinearMap.ker E).map T) := by
  rw [forall_ker_exists_same_image_iff_map_eq T E S hS]
  constructor
  · intro heq
    rw [heq]
  · intro hdim
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hS) hdim

/-- Elementary exact lifting criterion for two linear maps with a common
domain. -/
theorem map_ker_eq_top_iff_range_le_map_ker_of_surjective
    {K V Q W : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q]
    [AddCommGroup W] [Module K W]
    (E : V →ₗ[K] Q) (hE : Function.Surjective E)
    (T : V →ₗ[K] W) :
    (LinearMap.ker T).map E = ⊤ ↔
      LinearMap.range T ≤ (LinearMap.ker E).map T := by
  constructor
  · intro htop
    rintro _ ⟨v, rfl⟩
    have hEv : E v ∈ (LinearMap.ker T).map E := by
      rw [htop]
      trivial
    obtain ⟨k, hk, hEk⟩ := hEv
    refine ⟨v - k, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, hEk, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp hk, sub_zero]
  · intro hcorrect
    apply top_unique
    intro q _hq
    obtain ⟨v, rfl⟩ := hE q
    obtain ⟨z, hz, hTz⟩ := hcorrect ⟨v, rfl⟩
    refine ⟨v - z, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, hTz, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp hz, sub_zero]

/-- A `3 × 5` residue coefficient matrix.  This is the local presentation
appearing when an ideal of colength at most five needs three generators. -/
def threeRowRelationMap
    {K : Type*} [Field K] (A : Fin 5 → Fin 3 → K) :
    (Fin 5 → K) →ₗ[K] (Fin 3 → K) where
  toFun c j := ∑ i : Fin 5, c i * A i j
  map_add' := by
    intro c d
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp only [RingHom.id_apply]
    ring

/-- Five local generators mapping to a three-generated ideal always leave
at least two independent residue-field relations.  This is the complete
finite-dimensional local part of the socle relation in blueprint Lemma 3.2. -/
theorem two_le_finrank_ker_threeRowRelationMap
    {K : Type*} [Field K] (A : Fin 5 → Fin 3 → K) :
    2 ≤ Module.finrank K (LinearMap.ker (threeRowRelationMap A)) := by
  have hrange : Module.finrank K
      (LinearMap.range (threeRowRelationMap A)) ≤ 3 := by
    exact (LinearMap.range (threeRowRelationMap A)).finrank_le.trans_eq
      (by simp)
  have hrankNullity := (threeRowRelationMap A).finrank_range_add_finrank_ker
  have hdomain : Module.finrank K (Fin 5 → K) = 5 := by simp
  rw [hdomain] at hrankNullity
  omega

/-- In particular the local three-row relation space contains a nonzero
coefficient vector. -/
theorem exists_nonzero_threeRowRelation
    {K : Type*} [Field K] (A : Fin 5 → Fin 3 → K) :
    ∃ c : Fin 5 → K, threeRowRelationMap A c = 0 ∧ c ≠ 0 := by
  have htwo := two_le_finrank_ker_threeRowRelationMap A
  have hpos : 0 < Module.finrank K
      (LinearMap.ker (threeRowRelationMap A)) :=
    by omega
  obtain ⟨c, hc⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨c.1, LinearMap.mem_ker.mp c.2, ?_⟩
  intro hzero
  apply hc
  exact Subtype.ext hzero

/-- Coordinatewise degree-three flat restriction is onto. -/
theorem flatRhoThreeVector_surjective_globalLifting
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatRhoThreeVector hflat) := by
  intro c
  choose f hf using fun i : Fin 5 ↦ flatRhoThree_surjective hflat (c i)
  refine ⟨f, ?_⟩
  funext i
  exact hf i

/-- Every degree-six factor product can be cancelled using coefficient
cubics whose flat classes vanish.  This is the fixed-degree linear-algebra
content that global sheaf regularity would supply in its strongest form. -/
def HasFlatCubicDegreeSixCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  LinearMap.range
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ≤
    (LinearMap.ker (flatRhoThreeVector hflat)).map
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))

/-- The degree-six correction statement is exactly surjectivity of honest
exact cubic syzygies onto the five flat coefficient classes. -/
theorem flatCubicSyzygyClassSpace_eq_top_iff_degreeSixCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    flatCubicSyzygyClassSpace hflat u hu = ⊤ ↔
      HasFlatCubicDegreeSixCorrection hflat u hu := by
  exact map_ker_eq_top_iff_range_le_map_ker_of_surjective
    (flatRhoThreeVector hflat)
    (flatRhoThreeVector_surjective_globalLifting hflat)
    (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))

/-- If every flat coefficient vector is represented by an exact cubic
syzygy, the universal exact-syzygy submodule is the whole coefficient
module. -/
theorem universalFlatCubicSyzygySubmodule_eq_top_of_classSpace_eq_top
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hclass : flatCubicSyzygyClassSpace hflat u hu = ⊤) :
    universalFlatCubicSyzygySubmodule hflat u hu = ⊤ := by
  apply top_unique
  intro c _hc r
  rw [hclass]
  trivial

/-- Exact local form of the remaining lifting obstruction.  The honest
residue span of a submodule is nonzero exactly when one coefficient vector
has nonzero residue and its class in the quotient by the submodule lies in
the maximal-ideal multiple of the quotient range. -/
theorem residueSpan_ne_bot_iff_exists_nonzero_mkQ_rangeFiberLift
    {R : Type*} [CommRing R]
    (S : Submodule R (Fin 5 → R)) (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    residueSpanOfSubmodule S m ≠ ⊥ ↔
      ∃ e : Fin 5 → R,
        maximalResidueVector m e ≠ 0 ∧
          (⟨S.mkQ e, ⟨e, rfl⟩⟩ : LinearMap.range S.mkQ) ∈
            m.asIdeal •
              (⊤ : Submodule R (LinearMap.range S.mkQ)) := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  constructor
  · intro hne
    obtain ⟨d, hd, hdne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨e, heResidue, heRange⟩ :=
      (mem_residueSpan_iff_exists_mkQ_rangeFiberLift S m d).mp hd
    refine ⟨e, ?_, heRange⟩
    rw [heResidue]
    exact hdne
  · rintro ⟨e, heResidueNe, heRange⟩
    have heMem : maximalResidueVector m e ∈
        residueSpanOfSubmodule S m :=
      (mem_residueSpan_iff_exists_mkQ_rangeFiberLift
        S m (maximalResidueVector m e)).mpr ⟨e, rfl, heRange⟩
    intro hbot
    rw [hbot] at heMem
    exact heResidueNe (by simpa using heMem)

/-- Under degree-six correction, every maximal residue contains a nonzero
class represented by an honest universal cubic syzygy. -/
theorem exists_nonzero_mem_residueSpan_universal_of_degreeSixCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hcorrect : HasFlatCubicDegreeSixCorrection hflat u hu)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧
      d ≠ 0 := by
  classical
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have hclass : flatCubicSyzygyClassSpace hflat u hu = ⊤ :=
    (flatCubicSyzygyClassSpace_eq_top_iff_degreeSixCorrection
      hu ell hflat).2 hcorrect
  have huniversal : universalFlatCubicSyzygySubmodule hflat u hu = ⊤ :=
    universalFlatCubicSyzygySubmodule_eq_top_of_classSpace_eq_top
      hu ell hflat hclass
  let c : Fin 5 → FlatOperatorAlgebra hflat := Pi.single 0 1
  let d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
    maximalResidueVector m c
  refine ⟨d, ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨⟨c, ?_⟩, rfl⟩
    rw [huniversal]
    trivial
  · intro hd
    have hd₀ := congrFun hd (0 : Fin 5)
    have hdvalue : d 0 = 1 := by
      simp [d, c, maximalResidueVector]
      rfl
    rw [hdvalue] at hd₀
    exact one_ne_zero hd₀

end TernarySextic
