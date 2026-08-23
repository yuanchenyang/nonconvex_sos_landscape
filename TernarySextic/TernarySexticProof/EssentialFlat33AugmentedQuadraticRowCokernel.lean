import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticProductRangeLoss
import TernarySextic.TernarySexticProof.EssentialFlat33RhoOneEquiv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The exact augmented quadratic row-correction obstruction

The desired degree-two correction is an intersection-saturation statement.
This file expresses it as equality between two explicit submodules of the
three cubic rows.  It is the finite-dimensional cokernel left after the
degree-three augmented maximal-minor identities. -/

/-- Linear map defined by the three augmented row errors. -/
def essentialFlat33AugmentedQuadraticRowMap
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    ((Fin 5 → Form 2) × (Fin 2 → Form 2)) →ₗ[ℝ]
      (Fin 3 → Form 3) where
  toFun x := essentialFlat33AugmentedQuadraticRowError a s x.1 x.2
  map_add' := by
    intro x y
    funext j
    change
      ((∑ i : Fin 5, formMul (x.1 i + y.1 i) (a i j)) -
          ∑ k : Fin 2, formMul (x.2 k + y.2 k) (s k j)) =
        ((∑ i : Fin 5, formMul (x.1 i) (a i j)) -
            ∑ k : Fin 2, formMul (x.2 k) (s k j)) +
          ((∑ i : Fin 5, formMul (y.1 i) (a i j)) -
            ∑ k : Fin 2, formMul (y.2 k) (s k j))
    simp only [formMul_add_left, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r x
    funext j
    change
      ((∑ i : Fin 5, formMul (r • x.1 i) (a i j)) -
          ∑ k : Fin 2, formMul (r • x.2 k) (s k j)) =
        r • ((∑ i : Fin 5, formMul (x.1 i) (a i j)) -
          ∑ k : Fin 2, formMul (x.2 k) (s k j))
    simp only [formMul_smul_left, Finset.smul_sum, smul_sub]

/-- Cubics whose flat class lies in a chosen maximal ideal. -/
def flatCubicMaximalIdealSubmodule
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Form 3) :=
  (maximalIdealRealSubmodule m).comap (flatRhoThree hflat)

/-- Seven quadratic coefficient slots, split as five factor columns and two
Hilbert--Burch columns, all vanishing at the chosen maximal residue. -/
def essentialFlat33InvisibleAugmentedQuadraticCoefficients
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ ((Fin 5 → Form 2) × (Fin 2 → Form 2)) :=
  Submodule.prod
    (Submodule.pi Set.univ
      (fun _ : Fin 5 ↦ flatQuadraticMaximalIdealSubmodule m))
    (Submodule.pi Set.univ
      (fun _ : Fin 2 ↦ flatQuadraticMaximalIdealSubmodule m))

/-- Three cubic rows vanishing at the chosen maximal residue. -/
def essentialFlat33InvisibleCubicRows
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Fin 3 → Form 3) :=
  Submodule.pi Set.univ
    (fun _ : Fin 3 ↦ flatCubicMaximalIdealSubmodule m)

/-- Invisible quadratic coefficients always produce invisible cubic rows. -/
theorem map_invisibleAugmentedQuadraticCoefficients_le_invisibleCubicRows
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    (essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
        (essentialFlat33AugmentedQuadraticRowMap a s) ≤
      essentialFlat33InvisibleCubicRows m := by
  rintro r ⟨x, hx, rfl⟩ j _hj
  change flatRhoThree hflat
      (essentialFlat33AugmentedQuadraticRowError a s x.1 x.2 j) ∈
    m.asIdeal
  simp only [essentialFlat33AugmentedQuadraticRowError, map_sub,
    map_sum, flatRhoThree_formMul]
  apply m.asIdeal.sub_mem
  · apply Submodule.sum_mem
    intro i _hi
    exact m.asIdeal.mul_mem_right _ (hx.1 i (Set.mem_univ i))
  · apply Submodule.sum_mem
    intro k _hk
    exact m.asIdeal.mul_mem_right _ (hx.2 k (Set.mem_univ k))

/-- The invisible row image is contained in the intersection whose failure
of equality measures the correction obstruction. -/
theorem invisibleAugmentedQuadraticRowImage_le_range_inf_invisibleRows
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    (essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
        (essentialFlat33AugmentedQuadraticRowMap a s) ≤
      LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
        essentialFlat33InvisibleCubicRows m := by
  intro r hr
  refine ⟨?_,
    map_invisibleAugmentedQuadraticCoefficients_le_invisibleCubicRows
      a s m hr⟩
  obtain ⟨x, _hx, rfl⟩ := hr
  exact ⟨x, rfl⟩

/-- Exact intersection formulation of augmented quadratic row correction. -/
theorem augmentedQuadraticRowCorrection_iff_image_eq_range_inf
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33AugmentedQuadraticRowCorrection
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        (essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s) =
          LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
            essentialFlat33InvisibleCubicRows m := by
  constructor
  · intro hcorrect m
    apply le_antisymm
    · exact invisibleAugmentedQuadraticRowImage_le_range_inf_invisibleRows
        a s m
    · rintro r ⟨⟨x, hx⟩, hr⟩
      obtain ⟨df, dg, hdf, hdg, hrows⟩ :=
        hcorrect m x.1 x.2 (by
          intro j
          have hj := hr j (Set.mem_univ j)
          rw [← hx] at hj
          exact hj)
      refine ⟨(df, dg), ?_, ?_⟩
      · exact ⟨fun i _hi ↦ hdf i, fun k _hk ↦ hdg k⟩
      · exact hrows.trans hx
  · intro heq m f g herror
    have hr : essentialFlat33AugmentedQuadraticRowError a s f g ∈
        LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m := by
      refine ⟨⟨(f, g), rfl⟩, ?_⟩
      intro j _hj
      exact herror j
    rw [← heq m] at hr
    obtain ⟨x, hx, hrow⟩ := hr
    exact ⟨x.1, x.2,
      (fun i ↦ hx.1 i (Set.mem_univ i)),
      (fun k ↦ hx.2 k (Set.mem_univ k)), hrow⟩

/-- Finite-dimensional numerical form of the same cokernel obstruction. -/
theorem augmentedQuadraticRowCorrection_iff_finrank_eq
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33AugmentedQuadraticRowCorrection
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        Module.finrank ℝ
            ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
              (essentialFlat33AugmentedQuadraticRowMap a s)) =
          Module.finrank ℝ
            ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
              essentialFlat33InvisibleCubicRows m) := by
  rw [augmentedQuadraticRowCorrection_iff_image_eq_range_inf]
  constructor
  · intro h m
    rw [h m]
  · intro h m
    exact Submodule.eq_of_le_of_finrank_eq
      (invisibleAugmentedQuadraticRowImage_le_range_inf_invisibleRows a s m)
      (h m)

/-! ## Unconditional size bounds for the obstruction -/

/-- Restricting a linear map to a subspace can lose at most the codimension
of that subspace from its range. -/
private theorem finrank_range_le_finrank_map_add_finrank_quotient
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (U : Submodule K V) (M : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range M) ≤
      Module.finrank K (U.map M) + Module.finrank K (V ⧸ U) := by
  have hmap := (M.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hmap
  have hcomap : (LinearMap.ker M).comap U.subtype =
      (U ⊓ LinearMap.ker M).comap U.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at hmap
  have hinfLe : Module.finrank K ↑(U ⊓ LinearMap.ker M) ≤
      Module.finrank K ↑(LinearMap.ker M) :=
    Submodule.finrank_mono inf_le_right
  have hquot := U.finrank_quotient_add_finrank
  have hnull := M.finrank_range_add_finrank_ker
  omega

/-- Seven coordinate slots, split as five plus two, have quotient dimension
exactly seven times the one-coordinate quotient dimension. -/
private theorem finrank_augmentedPiProductQuotient_eq_seven_mul
    {K X : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (J : Submodule K X) :
    Module.finrank K
        (((Fin 5 → X) × (Fin 2 → X)) ⧸
          Submodule.prod
            (Submodule.pi Set.univ (fun _ : Fin 5 ↦ J))
            (Submodule.pi Set.univ (fun _ : Fin 2 ↦ J))) =
      7 * Module.finrank K (X ⧸ J) := by
  let q := Submodule.mkQ J
  let E : ((Fin 5 → X) × (Fin 2 → X)) →ₗ[K]
      ((Fin 5 → (X ⧸ J)) × (Fin 2 → (X ⧸ J))) :=
    (q.compLeft (Fin 5)).prodMap (q.compLeft (Fin 2))
  have hESurj : Function.Surjective E := by
    rintro ⟨c, b⟩
    choose f hf using fun i : Fin 5 ↦ Submodule.mkQ_surjective J (c i)
    choose g hg using fun k : Fin 2 ↦ Submodule.mkQ_surjective J (b k)
    refine ⟨(f, g), ?_⟩
    apply Prod.ext
    · funext i
      exact hf i
    · funext k
      exact hg k
  have hErange : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr hESurj
  have hEker : LinearMap.ker E =
      Submodule.prod
        (Submodule.pi Set.univ (fun _ : Fin 5 ↦ J))
        (Submodule.pi Set.univ (fun _ : Fin 2 ↦ J)) := by
    ext x
    simp only [LinearMap.mem_ker, E, LinearMap.prodMap_apply,
      Prod.mk_eq_zero]
    constructor
    · rintro ⟨hf, hg⟩
      refine ⟨?_, ?_⟩
      · intro i _hi
        have hi := congrFun hf i
        change Submodule.mkQ J (x.1 i) = 0 at hi
        exact (Submodule.Quotient.mk_eq_zero J).mp hi
      · intro k _hk
        have hk := congrFun hg k
        change Submodule.mkQ J (x.2 k) = 0 at hk
        exact (Submodule.Quotient.mk_eq_zero J).mp hk
    · intro hx
      refine ⟨funext (fun i ↦ ?_), funext (fun k ↦ ?_)⟩
      · change Submodule.mkQ J (x.1 i) = 0
        exact (Submodule.Quotient.mk_eq_zero J).mpr
          (hx.1 i (Set.mem_univ i))
      · change Submodule.mkQ J (x.2 k) = 0
        exact (Submodule.Quotient.mk_eq_zero J).mpr
          (hx.2 k (Set.mem_univ k))
  have htarget : Module.finrank K
      ((Fin 5 → (X ⧸ J)) × (Fin 2 → (X ⧸ J))) =
        7 * Module.finrank K (X ⧸ J) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two]
    omega
  have hnull := E.finrank_range_add_finrank_ker
  rw [hErange, finrank_top, hEker, htarget] at hnull
  have hquot := (Submodule.prod
    (Submodule.pi Set.univ (fun _ : Fin 5 ↦ J))
    (Submodule.pi Set.univ (fun _ : Fin 2 ↦ J))).finrank_quotient_add_finrank
  omega

/-- Exact coefficient-codimension formula before classifying the real
residue field. -/
theorem finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_eq
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Module.finrank ℝ
        (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸
          essentialFlat33InvisibleAugmentedQuadraticCoefficients m) =
      7 * Module.finrank ℝ
        (Form 2 ⧸ flatQuadraticMaximalIdealSubmodule m) := by
  exact finrank_augmentedPiProductQuotient_eq_seven_mul
    (flatQuadraticMaximalIdealSubmodule m)

/-- In the flat `(3,3)` case the seven invisible quadratic coefficient
slots have real codimension at most fourteen.  The bound is seven at a real
residue and fourteen at a nonreal residue. -/
theorem finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (_h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Module.finrank ℝ
        (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸
          essentialFlat33InvisibleAugmentedQuadraticCoefficients m) ≤ 14 := by
  let J := flatQuadraticMaximalIdealSubmodule m
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let Q := FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m
  letI finiteQ : Module.Finite ℝ Q :=
    Module.Finite.of_surjective
      (hM := finiteR)
      (Submodule.mkQ (maximalIdealRealSubmodule m))
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI scalarTower : IsScalarTower ℝ
      (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat) :=
    ⟨by
      intro r x y
      change (algebraMap ℝ (FlatOperatorAlgebra hflat) r * x) * y =
        algebraMap ℝ (FlatOperatorAlgebra hflat) r * (x * y)
      exact mul_assoc _ _ _⟩
  letI twoSided : m.asIdeal.IsTwoSided := Ideal.instIsTwoSided m.asIdeal
  letI fieldResidue : Field
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI algebraResidue : Algebra ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) ≤ 2 := by
    by_cases hreal : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1
    · omega
    · rw [finiteRealField_finrank_eq_two_of_ne_one hreal]
  have hQ : Module.finrank ℝ Q ≤ 2 := by
    have heq : Module.finrank ℝ Q = Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
      let e : Q ≃ₗ[ℝ] (FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
        dsimp [Q]
        exact @Submodule.Quotient.restrictScalarsEquiv
          (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat)
          _ _ selfModule ℝ _ _ moduleR scalarTower m.asIdeal
      exact e.finrank_eq
    omega
  let q : Form 2 →ₗ[ℝ] Q :=
    (Submodule.mkQ (maximalIdealRealSubmodule m)).comp
      (flatRhoTwo hflat)
  have hqSurj : Function.Surjective q := by
    intro z
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective
      (maximalIdealRealSubmodule m) z
    obtain ⟨f, hf⟩ := flatRhoTwo_surjective hflat r
    exact ⟨f, congrArg (Submodule.mkQ (maximalIdealRealSubmodule m)) hf⟩
  have hqRange : LinearMap.range q = ⊤ :=
    LinearMap.range_eq_top.mpr hqSurj
  have hqKer : LinearMap.ker q = J := by
    ext f
    change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat f) = 0 ↔ flatRhoTwo hflat f ∈ m.asIdeal
    exact Submodule.Quotient.mk_eq_zero _
  have hnull := q.finrank_range_add_finrank_ker
  rw [hqRange, finrank_top, hqKer, finrank_form_two] at hnull
  have hJquot := J.finrank_quotient_add_finrank
  rw [finrank_form_two] at hJquot
  have hJquotLe : Module.finrank ℝ
      (Form 2 ⧸ flatQuadraticMaximalIdealSubmodule m) ≤ 2 := by
    change Module.finrank ℝ (Form 2 ⧸ J) ≤ 2
    omega
  rw [finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_eq m]
  omega

/-- At a real maximal residue the seven coefficient slots have codimension
exactly seven (and in particular at most seven), rather than the uniform
real/nonreal bound fourteen. -/
theorem finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le_seven_of_real
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
        (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸
          essentialFlat33InvisibleAugmentedQuadraticCoefficients m) ≤ 7 := by
  let J := flatQuadraticMaximalIdealSubmodule m
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let Q := FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m
  letI finiteQ : Module.Finite ℝ Q :=
    Module.Finite.of_surjective
      (hM := finiteR)
      (Submodule.mkQ (maximalIdealRealSubmodule m))
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  letI selfModule : Module (FlatOperatorAlgebra hflat)
      (FlatOperatorAlgebra hflat) := Semiring.toModule
  letI scalarTower : IsScalarTower ℝ
      (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat) :=
    ⟨by
      intro r x y
      change (algebraMap ℝ (FlatOperatorAlgebra hflat) r * x) * y =
        algebraMap ℝ (FlatOperatorAlgebra hflat) r * (x * y)
      exact mul_assoc _ _ _⟩
  letI twoSided : m.asIdeal.IsTwoSided := Ideal.instIsTwoSided m.asIdeal
  letI fieldResidue : Field
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI algebraResidue : Algebra ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  have hQ : Module.finrank ℝ Q = 1 := by
    have heq : Module.finrank ℝ Q = Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
      let e : Q ≃ₗ[ℝ] (FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
        dsimp [Q]
        exact @Submodule.Quotient.restrictScalarsEquiv
          (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat)
          _ _ selfModule ℝ _ _ moduleR scalarTower m.asIdeal
      exact e.finrank_eq
    exact heq.trans hresidue
  let q : Form 2 →ₗ[ℝ] Q :=
    (Submodule.mkQ (maximalIdealRealSubmodule m)).comp
      (flatRhoTwo hflat)
  have hqSurj : Function.Surjective q := by
    intro z
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective
      (maximalIdealRealSubmodule m) z
    obtain ⟨f, hf⟩ := flatRhoTwo_surjective hflat r
    exact ⟨f, congrArg (Submodule.mkQ (maximalIdealRealSubmodule m)) hf⟩
  have hqRange : LinearMap.range q = ⊤ :=
    LinearMap.range_eq_top.mpr hqSurj
  have hqKer : LinearMap.ker q = J := by
    ext f
    change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat f) = 0 ↔ flatRhoTwo hflat f ∈ m.asIdeal
    exact Submodule.Quotient.mk_eq_zero _
  have hnull := q.finrank_range_add_finrank_ker
  rw [hqRange, finrank_top, hqKer, hQ, finrank_form_two] at hnull
  have hJquot := J.finrank_quotient_add_finrank
  rw [finrank_form_two] at hJquot
  have hJquotOne : Module.finrank ℝ
      (Form 2 ⧸ flatQuadraticMaximalIdealSubmodule m) = 1 := by
    change Module.finrank ℝ (Form 2 ⧸ J) = 1
    omega
  rw [finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_eq m,
    hJquotOne]

/-- The augmented row-correction cokernel has unconditional real dimension
at most fourteen in the flat `(3,3)` case.  Thus the unresolved equality is
a finite defect in a space of size at most fourteen, rather than an
unbounded saturation problem. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_fourteen
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 14 := by
  let U := essentialFlat33InvisibleAugmentedQuadraticCoefficients m
  let M := essentialFlat33AugmentedQuadraticRowMap a s
  calc
    Module.finrank ℝ ↑(LinearMap.range M ⊓
        essentialFlat33InvisibleCubicRows m) ≤
        Module.finrank ℝ (LinearMap.range M) :=
      Submodule.finrank_mono inf_le_left
    _ ≤ Module.finrank ℝ (U.map M) +
        Module.finrank ℝ
          (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸ U) :=
      finrank_range_le_finrank_map_add_finrank_quotient U M
    _ ≤ Module.finrank ℝ (U.map M) + 14 := by
      exact Nat.add_le_add_left
        (finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le
          h2 m) _

/-- The corresponding augmented row-correction cokernel bound is seven at
a real maximal residue. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_seven_of_real
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 7 := by
  let U := essentialFlat33InvisibleAugmentedQuadraticCoefficients m
  let M := essentialFlat33AugmentedQuadraticRowMap a s
  calc
    Module.finrank ℝ ↑(LinearMap.range M ⊓
        essentialFlat33InvisibleCubicRows m) ≤
        Module.finrank ℝ (LinearMap.range M) :=
      Submodule.finrank_mono inf_le_left
    _ ≤ Module.finrank ℝ (U.map M) +
        Module.finrank ℝ
          (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸ U) :=
      finrank_range_le_finrank_map_add_finrank_quotient U M
    _ ≤ Module.finrank ℝ (U.map M) + 7 := by
      exact Nat.add_le_add_left
        (finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le_seven_of_real
          m hreal) _

/-- If the augmented row map has even one output visible at the chosen
residue, the uniform defect bound improves strictly from fourteen to
thirteen.  This isolates visibility of the genuine Hilbert--Burch columns
as the first concrete input needed beyond dimension bookkeeping. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_visibleRange
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hvisible : ∃ x : (Fin 5 → Form 2) × (Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowMap a s x ∉
        essentialFlat33InvisibleCubicRows m) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 13 := by
  let U := essentialFlat33InvisibleAugmentedQuadraticCoefficients m
  let M := essentialFlat33AugmentedQuadraticRowMap a s
  let H := LinearMap.range M ⊓ essentialFlat33InvisibleCubicRows m
  have hHlt : H < LinearMap.range M := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    obtain ⟨x, hx⟩ := hvisible
    have hxin : M x ∈ H := by
      rw [heq]
      exact ⟨x, rfl⟩
    exact hx hxin.2
  have hstrict : Module.finrank ℝ H <
      Module.finrank ℝ (LinearMap.range M) :=
    Submodule.finrank_lt_finrank_of_lt hHlt
  have hrange : Module.finrank ℝ (LinearMap.range M) ≤
      Module.finrank ℝ (U.map M) + 14 := by
    calc
      Module.finrank ℝ (LinearMap.range M) ≤
          Module.finrank ℝ (U.map M) +
            Module.finrank ℝ
              (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸ U) :=
        finrank_range_le_finrank_map_add_finrank_quotient U M
      _ ≤ Module.finrank ℝ (U.map M) + 14 := by
        exact Nat.add_le_add_left
          (finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le
            h2 m) _
  change Module.finrank ℝ H ≤ Module.finrank ℝ (U.map M) + 13
  omega

/-- At a real residue, the same visible-output argument improves the sharp
coefficient-codimension bound from seven to six. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_visibleRange
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hvisible : ∃ x : (Fin 5 → Form 2) × (Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowMap a s x ∉
        essentialFlat33InvisibleCubicRows m) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 6 := by
  let U := essentialFlat33InvisibleAugmentedQuadraticCoefficients m
  let M := essentialFlat33AugmentedQuadraticRowMap a s
  let H := LinearMap.range M ⊓ essentialFlat33InvisibleCubicRows m
  have hHlt : H < LinearMap.range M := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    obtain ⟨x, hx⟩ := hvisible
    have hxin : M x ∈ H := by
      rw [heq]
      exact ⟨x, rfl⟩
    exact hx hxin.2
  have hstrict : Module.finrank ℝ H <
      Module.finrank ℝ (LinearMap.range M) :=
    Submodule.finrank_lt_finrank_of_lt hHlt
  have hrange : Module.finrank ℝ (LinearMap.range M) ≤
      Module.finrank ℝ (U.map M) + 7 := by
    calc
      Module.finrank ℝ (LinearMap.range M) ≤
          Module.finrank ℝ (U.map M) +
            Module.finrank ℝ
              (((Fin 5 → Form 2) × (Fin 2 → Form 2)) ⧸ U) :=
        finrank_range_le_finrank_map_add_finrank_quotient U M
      _ ≤ Module.finrank ℝ (U.map M) + 7 := by
        exact Nat.add_le_add_left
          (finrank_essentialFlat33_augmentedQuadraticCoefficientQuotient_le_seven_of_real
            m hreal) _
  change Module.finrank ℝ H ≤ Module.finrank ℝ (U.map M) + 6
  omega

/-- A single visible entry of either the five factor-cofactor columns or the
two Hilbert--Burch columns produces a visible output of the quadratic row
map. -/
theorem exists_visibleAugmentedQuadraticRowRange_of_visibleEntry
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hentry :
      (∃ (i : Fin 5) (j : Fin 3), flatRhoOne hflat (a i j) ∉ m.asIdeal) ∨
      (∃ (k : Fin 2) (j : Fin 3), flatRhoOne hflat (s k j) ∉ m.asIdeal)) :
    ∃ x : (Fin 5 → Form 2) × (Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowMap a s x ∉
        essentialFlat33InvisibleCubicRows m := by
  obtain ⟨q, hq⟩ := flatRhoTwo_surjective hflat 1
  rcases hentry with ⟨i, j, hij⟩ | ⟨k, j, hkj⟩
  · let f : Fin 5 → Form 2 := Pi.single i q
    refine ⟨(f, 0), ?_⟩
    intro hrow
    have hj := hrow j (Set.mem_univ j)
    change flatRhoThree hflat
      (essentialFlat33AugmentedQuadraticRowError a s f 0 j) ∈ m.asIdeal at hj
    have hform : essentialFlat33AugmentedQuadraticRowError a s f 0 j =
        formMul q (a i j) := by
      classical
      fin_cases i <;>
        simp [f, essentialFlat33AugmentedQuadraticRowError,
          Fin.sum_univ_succ]
    rw [hform, flatRhoThree_formMul, hq] at hj
    exact hij (by simpa using hj)
  · let g : Fin 2 → Form 2 := Pi.single k q
    refine ⟨(0, g), ?_⟩
    intro hrow
    have hj := hrow j (Set.mem_univ j)
    change flatRhoThree hflat
      (essentialFlat33AugmentedQuadraticRowError a s 0 g j) ∈ m.asIdeal at hj
    have hform : essentialFlat33AugmentedQuadraticRowError a s 0 g j =
        -formMul q (s k j) := by
      classical
      fin_cases k <;>
        simp [g, essentialFlat33AugmentedQuadraticRowError,
          Fin.sum_univ_succ]
    rw [hform, map_neg, flatRhoThree_formMul, hq] at hj
    exact hkj (by simpa using (m.asIdeal.neg_mem_iff.mp hj))

/-- The signed seven-column family underlying the quadratic row map. -/
def essentialFlat33QuadraticRowColumns
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Fin 7 → Fin 3 → Form 1 :=
  ![a 0, a 1, a 2, a 3, a 4, -s 0, -s 1]

private def essentialFlat33FactorColumnEmbedding : Fin 5 → Fin 7 :=
  fun i ↦ ⟨i.1, by omega⟩

/-- Independent factor cubics together with two independent honest
Hilbert--Burch relations give seven independent signed augmented columns. -/
theorem essentialFlat33QuadraticRowColumns_linearIndependent
    (q : Fin 3 → Form 2)
    (u : Fin 5 → Form 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hu : LinearIndependent ℝ u)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0) :
    LinearIndependent ℝ (essentialFlat33QuadraticRowColumns a s) := by
  rw [Fintype.linearIndependent_iff] at hu hsLI ⊢
  intro c hc z
  let T := quadricLinearRelationMap q
  have haT : ∀ t : Fin 5, T (a t) = u t := by
    intro t
    change (∑ j : Fin 3, formMul (q j) (a t j)) = u t
    exact (ha t).symm
  have hsT : ∀ k : Fin 2, T (s k) = 0 := by
    intro k
    exact hs k
  have hmap := congrArg T hc
  have hfactor : ∑ t : Fin 5,
      c (essentialFlat33FactorColumnEmbedding t) • u t = 0 := by
    simpa [essentialFlat33FactorColumnEmbedding,
      essentialFlat33QuadraticRowColumns, Fin.sum_univ_succ,
      haT, hsT] using hmap
  have hcFactor : ∀ t : Fin 5,
      c (essentialFlat33FactorColumnEmbedding t) = 0 := by
    intro t
    exact hu (fun i ↦ c (essentialFlat33FactorColumnEmbedding i)) hfactor t
  let d : Fin 2 → ℝ := ![c 5, c 6]
  have hsrel : ∑ k : Fin 2, d k • s k = 0 := by
    have hc0 := hcFactor 0
    have hc1 := hcFactor 1
    have hc2 := hcFactor 2
    have hc3 := hcFactor 3
    have hc4 := hcFactor 4
    simp [essentialFlat33FactorColumnEmbedding] at hc0 hc1 hc2 hc3 hc4
    have hc' : -(c 5 • s 0) + -(c 6 • s 1) = 0 := by
      simpa [essentialFlat33QuadraticRowColumns,
        Fin.sum_univ_succ, hc0, hc1, hc2, hc3, hc4,
        smul_neg] using hc
    rw [Fin.sum_univ_two]
    change c 5 • s 0 + c 6 • s 1 = 0
    apply neg_eq_zero.mp
    simpa only [neg_add_rev, add_comm] using hc'
  have hd : ∀ k : Fin 2, d k = 0 := by
    intro k
    exact hsLI d hsrel k
  fin_cases z
  · exact hcFactor 0
  · exact hcFactor 1
  · exact hcFactor 2
  · exact hcFactor 3
  · exact hcFactor 4
  · have := hd 0
    simpa [d] using this
  · have := hd 1
    simpa [d] using this

/-- Seven linearly independent augmented Hilbert--Burch columns cannot all
vanish at one maximal residue: the invisible part of three linear rows has
dimension at most six. -/
theorem exists_visibleEntry_of_augmentedColumns_linearIndependent
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hli : LinearIndependent ℝ (essentialFlat33QuadraticRowColumns a s))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    (∃ (i : Fin 5) (j : Fin 3), flatRhoOne hflat (a i j) ∉ m.asIdeal) ∨
      (∃ (k : Fin 2) (j : Fin 3), flatRhoOne hflat (s k j) ∉ m.asIdeal) := by
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let Q := FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m
  letI finiteQ : Module.Finite ℝ Q :=
    Module.Finite.of_surjective
      (hM := instModuleFiniteFlatOperatorAlgebra hflat)
      (Submodule.mkQ (maximalIdealRealSubmodule m))
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  let q : Form 1 →ₗ[ℝ] Q :=
    (Submodule.mkQ (maximalIdealRealSubmodule m)).comp
      (flatRhoOne hflat)
  let E : (Fin 3 → Form 1) →ₗ[ℝ] (Fin 3 → Q) :=
    q.compLeft (Fin 3)
  have hqSurj : Function.Surjective q := by
    intro z
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective
      (maximalIdealRealSubmodule m) z
    obtain ⟨f, hf⟩ :=
      flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2 r
    exact ⟨f, congrArg (Submodule.mkQ (maximalIdealRealSubmodule m)) hf⟩
  have hESurj : Function.Surjective E := by
    intro z
    choose f hf using fun j : Fin 3 ↦ hqSurj (z j)
    refine ⟨f, funext (fun j ↦ hf j)⟩
  have hErange : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr hESurj
  have hQpos : 0 < Module.finrank ℝ Q := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨Submodule.mkQ (maximalIdealRealSubmodule m) 1, ?_⟩
    intro hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact ((Ideal.ne_top_iff_one _).mp m.isMaximal.ne_top) hzero
  have hker : Module.finrank ℝ (LinearMap.ker E) ≤ 6 := by
    have hnull := E.finrank_range_add_finrank_ker
    rw [hErange, finrank_top, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype, finrank_form_one] at hnull
    simp only [Fin.sum_univ_three] at hnull
    omega
  by_contra hnone
  push Not at hnone
  have hall : ∀ (z : Fin 7) (j : Fin 3),
      flatRhoOne hflat (essentialFlat33QuadraticRowColumns a s z j) ∈
        m.asIdeal := by
    intro z j
    fin_cases z
    · exact hnone.1 0 j
    · exact hnone.1 1 j
    · exact hnone.1 2 j
    · exact hnone.1 3 j
    · exact hnone.1 4 j
    · change flatRhoOne hflat (-s 0 j) ∈ m.asIdeal
      rw [map_neg]
      exact m.asIdeal.neg_mem (hnone.2 0 j)
    · change flatRhoOne hflat (-s 1 j) ∈ m.asIdeal
      rw [map_neg]
      exact m.asIdeal.neg_mem (hnone.2 1 j)
  let c : Fin 7 → LinearMap.ker E := fun z ↦
    ⟨essentialFlat33QuadraticRowColumns a s z, by
      rw [LinearMap.mem_ker]
      funext j
      change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoOne hflat (essentialFlat33QuadraticRowColumns a s z j)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hall z j)⟩
  have hcLI : LinearIndependent ℝ c := by
    apply LinearIndependent.of_comp (LinearMap.ker E).subtype
    simpa [c, Function.comp_def] using hli
  have hseven : 7 ≤ Module.finrank ℝ (LinearMap.ker E) := by
    simpa using hcLI.fintype_card_le_finrank
  omega

/-- Consequently, one visible entry gives the strict defect-thirteen bound
without separately postulating a visible row-map output. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_visibleEntry
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hentry :
      (∃ (i : Fin 5) (j : Fin 3), flatRhoOne hflat (a i j) ∉ m.asIdeal) ∨
      (∃ (k : Fin 2) (j : Fin 3), flatRhoOne hflat (s k j) ∉ m.asIdeal)) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 13 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_visibleRange
    h2 a s m
      (exists_visibleAugmentedQuadraticRowRange_of_visibleEntry a s m hentry)

/-- At a real residue, a visible augmented entry improves the row-cokernel
bound from seven to six. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_visibleEntry
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hentry :
      (∃ (i : Fin 5) (j : Fin 3), flatRhoOne hflat (a i j) ∉ m.asIdeal) ∨
      (∃ (k : Fin 2) (j : Fin 3), flatRhoOne hflat (s k j) ∉ m.asIdeal)) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 6 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_visibleRange
    a s m hreal
      (exists_visibleAugmentedQuadraticRowRange_of_visibleEntry a s m hentry)

/-- Genuine seven-column independence supplies the visible entry at every
maximal residue, hence improves the uniform cokernel bound to thirteen. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_augmentedColumnsLI
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hli : LinearIndependent ℝ (essentialFlat33QuadraticRowColumns a s))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 13 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_visibleEntry
    h2 a s m
      (exists_visibleEntry_of_augmentedColumns_linearIndependent
        h1 h2 a s hli m)

/-- Independent genuine augmented columns improve the real-residue bound
from seven to six. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_augmentedColumnsLI
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hli : LinearIndependent ℝ (essentialFlat33QuadraticRowColumns a s))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 6 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_visibleEntry
    a s m hreal
      (exists_visibleEntry_of_augmentedColumns_linearIndependent
        h1 h2 a s hli m)

/-- For a genuine essential `(3,3)` presentation, independence of the five
factor cubics and the two Hilbert--Burch columns forces a strict improvement
of the universal augmented row-cokernel bound from fourteen to thirteen. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_presentation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 3 → Form 2)
    (u : Fin 5 → Form 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hu : LinearIndependent ℝ u)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 13 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_augmentedColumnsLI
    h1 h2 a s
      (essentialFlat33QuadraticRowColumns_linearIndependent
        q u a s hu hsLI ha hs)
      m

/-- The strict real-residue defect-six bound specialized to a genuine
essential `(3,3)` presentation. -/
theorem essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_presentation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 3 → Form 2)
    (u : Fin 5 → Form 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hu : LinearIndependent ℝ u)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
          ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
            (essentialFlat33AugmentedQuadraticRowMap a s)) + 6 :=
  essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_augmentedColumnsLI
    h1 h2 a s
      (essentialFlat33QuadraticRowColumns_linearIndependent
        q u a s hu hsLI ha hs)
      m hreal

/-- Numerical dimension of the remaining augmented row-correction
cokernel.  The preceding inclusion ensures that this subtraction measures
the actual dimension gap between the two sides. -/
def essentialFlat33AugmentedQuadraticRowCokernelDefect
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) : ℕ :=
  Module.finrank ℝ
      ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
        essentialFlat33InvisibleCubicRows m) -
    Module.finrank ℝ
      ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
        (essentialFlat33AugmentedQuadraticRowMap a s))

/-- Unconditionally, the entire essential `(3,3)` obstruction is one of
the fifteen integers `0,…,14`. -/
theorem essentialFlat33_augmentedQuadraticRowCokernelDefect_le_fourteen
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 14 := by
  have h := essentialFlat33_augmentedQuadraticRowCokernel_le_fourteen
    h2 a s m
  simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect]
  omega

/-- At a real maximal residue the bounded defect lies in `0,…,7`. -/
theorem essentialFlat33_augmentedQuadraticRowCokernelDefect_le_seven_of_real
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 7 := by
  have h := essentialFlat33_augmentedQuadraticRowCokernel_le_seven_of_real
    a s m hreal
  simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect]
  omega

/-- A single visible augmented output improves the defect bound to
`0,…,13`. -/
theorem essentialFlat33_augmentedQuadraticRowCokernelDefect_le_thirteen_of_visibleRange
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hvisible : ∃ x : (Fin 5 → Form 2) × (Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowMap a s x ∉
        essentialFlat33InvisibleCubicRows m) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 13 := by
  have h :=
    essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_visibleRange
      h2 a s m hvisible
  simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect]
  omega

/-- The genuine essential `(3,3)` Hilbert--Burch data therefore confines
the remaining row-correction defect to the fourteen values `0,…,13`. -/
theorem essentialFlat33_augmentedQuadraticRowCokernelDefect_le_thirteen_of_presentation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 3 → Form 2)
    (u : Fin 5 → Form 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hu : LinearIndependent ℝ u)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 13 := by
  have h :=
    essentialFlat33_augmentedQuadraticRowCokernel_le_thirteen_of_presentation
      h1 h2 q u a s hu hsLI ha hs m
  simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect]
  omega

/-- At a real maximal residue, genuine essential `(3,3)` data confines the
remaining defect to `0,…,6`. -/
theorem essentialFlat33_augmentedQuadraticRowCokernelDefect_le_six_of_real_presentation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 3 → Form 2)
    (u : Fin 5 → Form 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hu : LinearIndependent ℝ u)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    essentialFlat33AugmentedQuadraticRowCokernelDefect a s m ≤ 6 := by
  have h :=
    essentialFlat33_augmentedQuadraticRowCokernel_le_six_of_real_presentation
      h1 h2 q u a s hu hsLI ha hs m hreal
  simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect]
  omega

/-- Row correction is now reduced to vanishing of the explicit bounded
natural-number defect at each maximal residue. -/
theorem augmentedQuadraticRowCorrection_iff_cokernelDefect_eq_zero
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33AugmentedQuadraticRowCorrection
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        essentialFlat33AugmentedQuadraticRowCokernelDefect a s m = 0 := by
  rw [augmentedQuadraticRowCorrection_iff_finrank_eq]
  constructor
  · intro h m
    simp [essentialFlat33AugmentedQuadraticRowCokernelDefect, h m]
  · intro h m
    have hle :=
      invisibleAugmentedQuadraticRowImage_le_range_inf_invisibleRows a s m
    have hdimLe := Submodule.finrank_mono hle
    have hreverse : Module.finrank ℝ
        ↑(LinearMap.range (essentialFlat33AugmentedQuadraticRowMap a s) ⊓
          essentialFlat33InvisibleCubicRows m) ≤
      Module.finrank ℝ
        ↑((essentialFlat33InvisibleAugmentedQuadraticCoefficients m).map
          (essentialFlat33AugmentedQuadraticRowMap a s)) := by
      have hz := h m
      simp only [essentialFlat33AugmentedQuadraticRowCokernelDefect,
        Nat.sub_eq_zero_iff_le] at hz
      exact hz
    omega

end TernarySextic
