import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIQuarticFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Visible dimension of binary local relations

We work with the quotient by the underlying real subspace of a maximal
ideal.  This avoids installing quotient-ring scalar instances in definition
signatures, while retaining exactly the residue dimensions one and two. -/

/-- Coordinatewise quotient by the real subspace underlying a maximal
ideal. -/
def binaryFlat33MaximalRealQuotientVectorMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 5 →
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m)) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact (Submodule.mkQ (maximalIdealRealSubmodule m)).compLeft (Fin 5)

theorem binaryFlat33MaximalRealQuotientVectorMap_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Function.Surjective (binaryFlat33MaximalRealQuotientVectorMap m) := by
  intro d
  choose z hz using fun i : Fin 5 ↦
    Submodule.mkQ_surjective (maximalIdealRealSubmodule m) (d i)
  refine ⟨z, ?_⟩
  funext i
  exact hz i

/-- Quotient the two cofactor-row values by the same maximal ideal.  Its
kernel is precisely the local cofactor relation space. -/
def binaryFlat33MaximalRealQuotientCofactorMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 2 →
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m)) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact ((Submodule.mkQ (maximalIdealRealSubmodule m)).compLeft (Fin 2)).comp
    (binaryFlat33CofactorRelationMapReal hflat a c)

theorem ker_binaryFlat33MaximalRealQuotientCofactorMap_eq_local
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    LinearMap.ker
        (binaryFlat33MaximalRealQuotientCofactorMap hflat a c m) =
      binaryFlat33LocalCofactorRelationSpace hflat a c m := by
  ext z
  rw [LinearMap.mem_ker,
    mem_binaryFlat33LocalCofactorRelationSpace_iff]
  constructor
  · intro hz j
    have hj := congrFun hz j
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flat33CofactorRelationMap a c z j) = 0 at hj
    exact (Submodule.Quotient.mk_eq_zero _).mp hj
  · intro hz
    funext j
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flat33CofactorRelationMap a c z j) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hz j)

/-- Residue projection restricted to the local relation space. -/
def binaryFlat33LocalVisibleQuotientMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    binaryFlat33LocalCofactorRelationSpace hflat a c m →ₗ[ℝ]
      (Fin 5 →
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m)) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact (binaryFlat33MaximalRealQuotientVectorMap m).comp
    (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype

theorem ker_binaryFlat33LocalVisibleQuotientMap_eq_invisible
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    LinearMap.ker (binaryFlat33LocalVisibleQuotientMap hflat a c m) =
      binaryFlat33InvisibleLocalRelationPart hflat a c m := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    apply (mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
      hflat a c m z.1).mpr
    refine ⟨z.2, ?_⟩
    funext i
    have hi := congrFun hz i
    change Submodule.mkQ (maximalIdealRealSubmodule m) (z.1 i) = 0 at hi
    exact hi
  · intro hz
    have hz' := (mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
      hflat a c m z.1).mp hz
    funext i
    change Submodule.mkQ (maximalIdealRealSubmodule m) (z.1 i) = 0
    exact congrFun hz'.2 i

/-- General visible-codimension estimate: the gap is at least three times
the real dimension of the residue quotient. -/
theorem binaryFlat33_three_mul_residueFinrank_le_visibleLocalRelationCodimension
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) +
      3 * Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) ≤
      Module.finrank ℝ
        (binaryFlat33LocalCofactorRelationSpace hflat a c m) := by
  letI finiteFlat : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI freeFlat : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  letI finitePiFlat : FiniteDimensional ℝ
      (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Finite.pi
      (h := fun _i ↦ instModuleFiniteFlatOperatorAlgebra hflat)
  letI freePiFlat : Module.Free ℝ
      (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Free.pi ℝ (fun _ : Fin 5 ↦ FlatOperatorAlgebra hflat)
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let Q := FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m
  change Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) +
      3 * Module.finrank ℝ Q ≤
    Module.finrank ℝ
      (binaryFlat33LocalCofactorRelationSpace hflat a c m)
  let qReal := Submodule.mkQ (maximalIdealRealSubmodule m)
  letI finiteQ : Module.Finite ℝ Q :=
    Module.Finite.of_surjective (hM := finiteFlat) qReal
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  let T := binaryFlat33MaximalRealQuotientCofactorMap hflat a c m
  have hTnull := @LinearMap.finrank_range_add_finrank_ker
    ℝ (Fin 5 → FlatOperatorAlgebra hflat)
      inferInstance inferInstance inferInstance
    (Fin 2 → Q) inferInstance inferInstance finitePiFlat T
  have hTker : LinearMap.ker T =
      binaryFlat33LocalCofactorRelationSpace hflat a c m := by
    simpa only [T] using
      ker_binaryFlat33MaximalRealQuotientCofactorMap_eq_local hflat a c m
  have hTnull' : Module.finrank ℝ (LinearMap.range T) +
        Module.finrank ℝ
          (binaryFlat33LocalCofactorRelationSpace hflat a c m) =
      Module.finrank ℝ (Fin 5 → FlatOperatorAlgebra hflat) := by
    have hkerdim := congrArg
      (fun W : Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) ↦
        Module.finrank ℝ ↥W) hTker
    change Module.finrank ℝ (LinearMap.ker T) =
      Module.finrank ℝ
        (binaryFlat33LocalCofactorRelationSpace hflat a c m) at hkerdim
    calc
      Module.finrank ℝ (LinearMap.range T) +
            Module.finrank ℝ
              (binaryFlat33LocalCofactorRelationSpace hflat a c m) =
          Module.finrank ℝ (LinearMap.range T) +
            Module.finrank ℝ (LinearMap.ker T) := by rw [hkerdim]
      _ = _ := hTnull
  have hTrange : Module.finrank ℝ (LinearMap.range T) ≤
      2 * Module.finrank ℝ Q := by
    have hle := (LinearMap.range T).finrank_le
    have hcodim : Module.finrank ℝ (Fin 2 → Q) =
        2 * Module.finrank ℝ Q := by
      rw [Module.finrank_pi_fintype]
      simp only [Fin.sum_univ_two, two_mul]
    exact hle.trans_eq hcodim
  have hQnull :=
    @LinearMap.finrank_range_add_finrank_ker
      ℝ (Fin 5 → FlatOperatorAlgebra hflat)
        inferInstance inferInstance inferInstance
      (Fin 5 → Q) inferInstance inferInstance finitePiFlat
      (binaryFlat33MaximalRealQuotientVectorMap m)
  have hQrange : LinearMap.range
      (binaryFlat33MaximalRealQuotientVectorMap m) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (binaryFlat33MaximalRealQuotientVectorMap_surjective m)
  have hQrangedim := congrArg
    (fun W : Submodule ℝ (Fin 5 → Q) ↦ Module.finrank ℝ ↥W) hQrange
  change Module.finrank ℝ
      (LinearMap.range (binaryFlat33MaximalRealQuotientVectorMap m)) =
      Module.finrank ℝ (⊤ : Submodule ℝ (Fin 5 → Q)) at hQrangedim
  rw [finrank_top] at hQrangedim
  have hQpi : Module.finrank ℝ (Fin 5 → Q) =
      5 * Module.finrank ℝ Q := by
    rw [Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_five]
    omega
  have hQnull' : 5 * Module.finrank ℝ Q +
        Module.finrank ℝ
          (LinearMap.ker (binaryFlat33MaximalRealQuotientVectorMap m)) =
      Module.finrank ℝ (Fin 5 → FlatOperatorAlgebra hflat) := by
    have hrangeFive : Module.finrank ℝ
        (LinearMap.range (binaryFlat33MaximalRealQuotientVectorMap m)) =
        5 * Module.finrank ℝ Q := hQrangedim.trans hQpi
    calc
      5 * Module.finrank ℝ Q +
            Module.finrank ℝ
              (LinearMap.ker (binaryFlat33MaximalRealQuotientVectorMap m)) =
          Module.finrank ℝ
              (LinearMap.range (binaryFlat33MaximalRealQuotientVectorMap m)) +
            Module.finrank ℝ
              (LinearMap.ker (binaryFlat33MaximalRealQuotientVectorMap m)) := by
                rw [hrangeFive]
      _ = _ := hQnull
  have hNker : LinearMap.ker
      (binaryFlat33MaximalRealQuotientVectorMap m) ≤
      binaryFlat33LocalCofactorRelationSpace hflat a c m := by
    intro z hz
    apply (mem_binaryFlat33LocalCofactorRelationSpace_iff
      hflat a c m z).mpr
    intro j
    have hzcoord : ∀ i, z i ∈ m.asIdeal := by
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp hz) i
      change Submodule.mkQ (maximalIdealRealSubmodule m) (z i) = 0 at hi
      exact (Submodule.Quotient.mk_eq_zero _).mp hi
    rw [flat33CofactorRelationMap_apply]
    apply m.asIdeal.sum_mem
    intro i _hi
    exact m.asIdeal.mul_mem_right _ (hzcoord i)
  let visibleEquiv :
      LinearMap.ker (binaryFlat33MaximalRealQuotientVectorMap m) ≃ₗ[ℝ]
        binaryFlat33InvisibleLocalRelationPart hflat a c m := {
    toFun := fun z ↦ ⟨⟨z.1, hNker z.2⟩, by
      apply (mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
        hflat a c m z.1).mpr
      refine ⟨hNker z.2, ?_⟩
      funext i
      exact congrFun (LinearMap.mem_ker.mp z.2) i⟩
    invFun := fun z ↦ ⟨z.1.1, by
      apply LinearMap.mem_ker.mpr
      funext i
      have hz := (mem_binaryFlat33InvisibleLocalCofactorRelationSpace_iff
        hflat a c m z.1.1).mp z.2
      exact congrFun hz.2 i⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl }
  have hVisibleDim := visibleEquiv.finrank_eq
  change Module.finrank ℝ
      (LinearMap.ker (binaryFlat33MaximalRealQuotientVectorMap m)) =
    Module.finrank ℝ
      (binaryFlat33InvisibleLocalRelationPart hflat a c m) at hVisibleDim
  omega

/-- Every component has at least three visible real directions. -/
theorem binaryFlat33_three_le_visibleLocalRelationCodimension
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) + 3 ≤
      Module.finrank ℝ
        (binaryFlat33LocalCofactorRelationSpace hflat a c m) := by
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  have hgap :=
    binaryFlat33_three_mul_residueFinrank_le_visibleLocalRelationCodimension
      hflat a c m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  rcases finiteRealField_finrank_eq_one_or_two
      (K := FlatOperatorAlgebra hflat ⧸ m.asIdeal) with hQ | hQ
  · have hQreal : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 1 := by
      simpa only [maximalIdealRealSubmodule] using hQ
    rw [hQreal] at hgap
    norm_num at hgap ⊢
    exact hgap
  · have hQreal : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 2 := by
      simpa only [maximalIdealRealSubmodule] using hQ
    rw [hQreal] at hgap
    omega

/-- A nonreal component has at least six visible real directions. -/
theorem binaryFlat33_six_le_visibleLocalRelationCodimension_of_nonreal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    Module.finrank ℝ
        (binaryFlat33InvisibleLocalRelationPart hflat a c m) + 6 ≤
      Module.finrank ℝ
        (binaryFlat33LocalCofactorRelationSpace hflat a c m) := by
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  have hgap :=
    binaryFlat33_three_mul_residueFinrank_le_visibleLocalRelationCodimension
      hflat a c m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hQ : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 2 := by
    simpa only [maximalIdealRealSubmodule] using
      finiteRealField_finrank_eq_two_of_ne_one hnonreal
  rw [hQ] at hgap
  norm_num at hgap ⊢
  exact hgap

end TernarySextic
