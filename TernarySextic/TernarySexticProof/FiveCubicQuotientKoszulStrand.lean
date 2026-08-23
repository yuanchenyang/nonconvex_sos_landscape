import TernarySextic.TernarySexticProof.FiveCubicKoszulDimension
import TernarySextic.TernarySexticProof.FiveCubicQuadraticSyzygySocleBridge
import TernarySextic.TernarySexticProof.HomogeneousCoordinateKoszul
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

/-! # The degree-five quotient Koszul strand of a cubic five-plane

This file realizes the abstract `6 → 15 → 15` dimension budget on the
degree pieces of `Form / (L)`, where `L` is a five-plane of cubics.  The
fixed-degree exactness is transported from the honest homogeneous coordinate
Koszul complex; this keeps the hidden homogenizing coordinate and all degree
tags honest.
-/

open scoped BigOperators

@[simp] private theorem homogenizeForm_variableLinearForm_zero_degreeFiveKoszul :
    homogenizeForm (variableLinearForm 0) = MvPolynomial.X (0 : Fin 3) := by
  simpa using homogenizeForm_taggedStandardLinearFamily (0 : Fin 3)

@[simp] private theorem homogenizeForm_variableLinearForm_one_degreeFiveKoszul :
    homogenizeForm (variableLinearForm 1) = MvPolynomial.X (1 : Fin 3) := by
  simpa using homogenizeForm_taggedStandardLinearFamily (1 : Fin 3)

@[simp] private theorem homogenizeForm_homogenizingLinearForm_degreeFiveKoszul :
    homogenizeForm homogenizingLinearForm = MvPolynomial.X (2 : Fin 3) := by
  simpa using homogenizeForm_taggedStandardLinearFamily (2 : Fin 3)

/-- Multiply one tagged form by each of the three projective coordinates. -/
def taggedCoordinateKoszulScalarMap (d : ℕ) :
    Form d →ₗ[ℝ] (Fin 3 → Form (d + 1)) where
  toFun f i := formMul f (taggedStandardLinearFamily i)
  map_add' f g := by
    funext i
    exact formMul_add_left f g (taggedStandardLinearFamily i)
  map_smul' c f := by
    funext i
    exact formMul_smul_left c f (taggedStandardLinearFamily i)

@[simp] theorem taggedCoordinateKoszulScalarMap_apply
    (d : ℕ) (f : Form d) (i : Fin 3) :
    taggedCoordinateKoszulScalarMap d f i =
      formMul f (taggedStandardLinearFamily i) := rfl

/-- The cross-product differential on tagged fixed-degree coefficients. -/
def taggedCoordinateKoszulCrossMap (d : ℕ) :
    (Fin 3 → Form d) →ₗ[ℝ] (Fin 3 → Form (d + 1)) where
  toFun a := ![
    formMul (a 2) (taggedStandardLinearFamily 1) -
      formMul (a 1) (taggedStandardLinearFamily 2),
    formMul (a 0) (taggedStandardLinearFamily 2) -
      formMul (a 2) (taggedStandardLinearFamily 0),
    formMul (a 1) (taggedStandardLinearFamily 0) -
      formMul (a 0) (taggedStandardLinearFamily 1)]
  map_add' a b := by
    funext i
    fin_cases i <;> simp [formMul_add_left] <;> abel
  map_smul' c a := by
    funext i
    fin_cases i <;> simp [formMul_smul_left, smul_sub]

@[simp] theorem taggedCoordinateKoszulCrossMap_apply_zero
    (d : ℕ) (a : Fin 3 → Form d) :
    taggedCoordinateKoszulCrossMap d a 0 =
      formMul (a 2) (taggedStandardLinearFamily 1) -
        formMul (a 1) (taggedStandardLinearFamily 2) := rfl

@[simp] theorem taggedCoordinateKoszulCrossMap_apply_one
    (d : ℕ) (a : Fin 3 → Form d) :
    taggedCoordinateKoszulCrossMap d a 1 =
      formMul (a 0) (taggedStandardLinearFamily 2) -
        formMul (a 2) (taggedStandardLinearFamily 0) := rfl

@[simp] theorem taggedCoordinateKoszulCrossMap_apply_two
    (d : ℕ) (a : Fin 3 → Form d) :
    taggedCoordinateKoszulCrossMap d a 2 =
      formMul (a 1) (taggedStandardLinearFamily 0) -
        formMul (a 0) (taggedStandardLinearFamily 1) := rfl

/-- The dot-product differential on tagged fixed-degree coefficients. -/
def taggedCoordinateKoszulDotMap (d : ℕ) :
    (Fin 3 → Form d) →ₗ[ℝ] Form (d + 1) where
  toFun a := ∑ i : Fin 3, formMul (a i) (taggedStandardLinearFamily i)
  map_add' a b := by
    simp only [Pi.add_apply, formMul_add_left, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, RingHom.id_apply, formMul_smul_left,
      ← Finset.smul_sum]

@[simp] theorem taggedCoordinateKoszulDotMap_apply
    (d : ℕ) (a : Fin 3 → Form d) :
    taggedCoordinateKoszulDotMap d a =
      ∑ i : Fin 3, formMul (a i) (taggedStandardLinearFamily i) := rfl

theorem taggedCoordinateKoszulCrossMap_scalarMap_eq_zero
    (d : ℕ) (f : Form d) :
    taggedCoordinateKoszulCrossMap (d + 1)
      (taggedCoordinateKoszulScalarMap d f) = 0 := by
  funext i
  fin_cases i <;>
    apply Subtype.ext <;>
    simp [taggedCoordinateKoszulCrossMap,
      taggedCoordinateKoszulScalarMap, formMul]
  all_goals ring

theorem taggedCoordinateKoszulDotMap_crossMap_eq_zero
    (d : ℕ) (a : Fin 3 → Form d) :
    taggedCoordinateKoszulDotMap (d + 1)
      (taggedCoordinateKoszulCrossMap d a) = 0 := by
  apply Subtype.ext
  simp [taggedCoordinateKoszulDotMap,
    taggedCoordinateKoszulCrossMap, Fin.sum_univ_three, formMul]
  ring

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_homogeneousSubmodule_degreeFiveKoszul
    (f : HomogeneousPolynomial) (n : ℕ) :
    ((DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) :
      HomogeneousPolynomial) = MvPolynomial.homogeneousComponent n f := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  let D : DirectSum.Decomposition
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) := inferInstance
  have hD : D = MvPolynomial.decomposition := Subsingleton.elim _ _
  change (D.decompose' f n).1 = MvPolynomial.homogeneousComponent n f
  rw [hD]
  exact MvPolynomial.decomposition.decompose'_apply f n

private theorem homogeneousComponent_four_mul_right_coordinate
    (a : HomogeneousPolynomial) (i : Fin 3) :
    MvPolynomial.homogeneousComponent 4 (a * homCoordinate i) =
      MvPolynomial.homogeneousComponent 3 a * homCoordinate i := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := homCoordinate i)
    (MvPolynomial.isHomogeneous_X ℝ i) (by omega : 1 ≤ 4)
  rw [coe_decompose_homogeneousSubmodule_degreeFiveKoszul,
    coe_decompose_homogeneousSubmodule_degreeFiveKoszul] at h
  simpa using h

/-- Fixed-degree exactness at `Form 4 ^ 3`: every tagged coordinate-dot
relation has a cross preimage with tagged cubic coefficients. -/
theorem exists_taggedCoordinateKoszulCross_of_dot_eq_zero_four
    (a : Fin 3 → Form 4)
    (ha : taggedCoordinateKoszulDotMap 4 a = 0) :
    ∃ b : Fin 3 → Form 3,
      taggedCoordinateKoszulCrossMap 3 b = a := by
  let A : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (a i)
  have hA : ∀ i : Fin 3, (A i).IsHomogeneous 4 :=
    fun i ↦ homogenizeForm_isHomogeneous (a i)
  have hdot : koszulDot3 homCoordinate A = 0 := by
    have h := congrArg (@homogenizeForm 5) ha
    change homCoordinate 0 * A 0 + homCoordinate 1 * A 1 +
      homCoordinate 2 * A 2 = 0
    simpa [taggedCoordinateKoszulDotMap, koszulDot3, A,
      Fin.sum_univ_three, homCoordinate,
      homogenizeForm_taggedStandardLinearFamily, mul_comm] using h
  obtain ⟨beta, hbeta⟩ :=
    homCoordinate_koszulExact.dot_eq_zero A hdot
  let beta3 : Fin 3 → HomogeneousPolynomial := fun i ↦
    MvPolynomial.homogeneousComponent 3 (beta i)
  have hbeta3 : ∀ i : Fin 3, (beta3 i).IsHomogeneous 3 :=
    fun i ↦ MvPolynomial.homogeneousComponent_isHomogeneous 3 (beta i)
  choose b hb using fun i ↦
    exists_form_homogenizeForm_eq_of_isHomogeneous (hbeta3 i)
  refine ⟨b, funext fun i ↦ ?_⟩
  apply homogenizeForm_injective 4
  have hi := congrFun hbeta i
  fin_cases i
  · simp [koszulCross3] at hi
    have hi4 := congrArg (MvPolynomial.homogeneousComponent 4) hi
    have hA0 : MvPolynomial.homogeneousComponent 4 (A 0) = A 0 := by
      simpa using MvPolynomial.homogeneousComponent_of_mem (hA 0)
    rw [hA0, map_sub,
      mul_comm (homCoordinate 1) (beta 2),
      mul_comm (homCoordinate 2) (beta 1),
      homogeneousComponent_four_mul_right_coordinate,
      homogeneousComponent_four_mul_right_coordinate] at hi4
    simpa [taggedCoordinateKoszulCrossMap, A, beta3, hb,
      homogenizeForm_sub, homogenizeForm_formMul,
      homogenizeForm_taggedStandardLinearFamily, homCoordinate, mul_comm]
      using hi4.symm

  · simp [koszulCross3] at hi
    have hi4 := congrArg (MvPolynomial.homogeneousComponent 4) hi
    have hA1 : MvPolynomial.homogeneousComponent 4 (A 1) = A 1 := by
      simpa using MvPolynomial.homogeneousComponent_of_mem (hA 1)
    rw [hA1, map_sub,
      mul_comm (homCoordinate 2) (beta 0),
      mul_comm (homCoordinate 0) (beta 2),
      homogeneousComponent_four_mul_right_coordinate,
      homogeneousComponent_four_mul_right_coordinate] at hi4
    simpa [taggedCoordinateKoszulCrossMap, A, beta3, hb,
      homogenizeForm_sub, homogenizeForm_formMul,
      homogenizeForm_taggedStandardLinearFamily, homCoordinate, mul_comm]
      using hi4.symm
  · simp [koszulCross3] at hi
    have hi4 := congrArg (MvPolynomial.homogeneousComponent 4) hi
    have hA2 : MvPolynomial.homogeneousComponent 4 (A 2) = A 2 := by
      simpa using MvPolynomial.homogeneousComponent_of_mem (hA 2)
    rw [hA2, map_sub,
      mul_comm (homCoordinate 0) (beta 1),
      mul_comm (homCoordinate 1) (beta 0),
      homogeneousComponent_four_mul_right_coordinate,
      homogeneousComponent_four_mul_right_coordinate] at hi4
    simpa [taggedCoordinateKoszulCrossMap, A, beta3, hb,
      homogenizeForm_sub, homogenizeForm_formMul,
      homogenizeForm_taggedStandardLinearFamily, homCoordinate, mul_comm]
      using hi4.symm

/-! ## The quotient degree strand -/

/-- The degree-four part of the ideal generated by `L` in degree three. -/
def fiveCubicQuarticIdeal (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Form 4) :=
  submoduleProduct L (⊤ : Submodule ℝ (Form 1))

/-- The degree-five part of the ideal generated by `L` in degree three. -/
def fiveCubicQuinticIdeal (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Form 5) :=
  submoduleProduct L (⊤ : Submodule ℝ (Form 2))

/-- Coordinatewise copies of the cubic ideal piece. -/
def fiveCubicPiIdeal (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Fin 3 → Form 3) :=
  Submodule.pi Set.univ (fun _ : Fin 3 ↦ L)

/-- Coordinatewise copies of the quartic ideal piece. -/
def fiveQuarticPiIdeal (L : Submodule ℝ (Form 3)) :
    Submodule ℝ (Fin 3 → Form 4) :=
  Submodule.pi Set.univ (fun _ : Fin 3 ↦ fiveCubicQuarticIdeal L)

/-- Multiplying the cubic ideal piece twice by linear forms lands in its
degree-five piece. -/
theorem fiveCubicQuarticIdeal_linearProduct_le_quinticIdeal
    (L : Submodule ℝ (Form 3)) :
    submoduleProduct (fiveCubicQuarticIdeal L)
        (⊤ : Submodule ℝ (Form 1)) ≤
      fiveCubicQuinticIdeal L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  refine Submodule.span_induction
    (p := fun (f : Form 4) _hf ↦
      formMul f (z.2 : Form 1) ∈ fiveCubicQuinticIdeal L)
    ?_ ?_ ?_ ?_ z.1.2
  · rintro _ ⟨y, rfl⟩
    have hmem : formMul (y.1 : Form 3)
        (formMul (y.2 : Form 1) (z.2 : Form 1)) ∈
        fiveCubicQuinticIdeal L :=
      formMul_mem_submoduleProduct y.1.2 Submodule.mem_top
    have hassoc : formMul
          (formMul (y.1 : Form 3) (y.2 : Form 1)) (z.2 : Form 1) =
        formMul (y.1 : Form 3)
          (formMul (y.2 : Form 1) (z.2 : Form 1)) := by
      apply Subtype.ext
      exact formMul_assoc (y.1 : Form 3) (y.2 : Form 1) (z.2 : Form 1)
    rwa [hassoc]
  · simp
  · intro f g _hf _hg hf hg
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro c f _hf hf
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hf

/-- The left arrow of the degree-five quotient Koszul strand. -/
def fiveCubicQuotientKoszulD3 (L : Submodule ℝ (Form 3)) :
    Form 2 →ₗ[ℝ] ((Fin 3 → Form 3) ⧸ (fiveCubicPiIdeal L)) :=
  (fiveCubicPiIdeal L).mkQ.comp (taggedCoordinateKoszulScalarMap 2)

/-- The middle arrow of the degree-five quotient Koszul strand. -/
def fiveCubicQuotientKoszulD2 (L : Submodule ℝ (Form 3)) :
    ((Fin 3 → Form 3) ⧸ (fiveCubicPiIdeal L)) →ₗ[ℝ]
    ((Fin 3 → Form 4) ⧸ (fiveQuarticPiIdeal L)) :=
  (fiveCubicPiIdeal L).mapQ (fiveQuarticPiIdeal L)
    (taggedCoordinateKoszulCrossMap 3) (by
      intro a ha i _hi
      have hmem : ∀ j : Fin 3, a j ∈ L :=
        fun j ↦ ha j (Set.mem_univ j)
      fin_cases i
      · exact (fiveCubicQuarticIdeal L).sub_mem
          (formMul_mem_submoduleProduct (hmem 2) Submodule.mem_top)
          (formMul_mem_submoduleProduct (hmem 1) Submodule.mem_top)
      · exact (fiveCubicQuarticIdeal L).sub_mem
          (formMul_mem_submoduleProduct (hmem 0) Submodule.mem_top)
          (formMul_mem_submoduleProduct (hmem 2) Submodule.mem_top)
      · exact (fiveCubicQuarticIdeal L).sub_mem
          (formMul_mem_submoduleProduct (hmem 1) Submodule.mem_top)
          (formMul_mem_submoduleProduct (hmem 0) Submodule.mem_top))

/-- The last arrow of the degree-five quotient Koszul strand. -/
def fiveCubicQuotientKoszulD1 (L : Submodule ℝ (Form 3)) :
    ((Fin 3 → Form 4) ⧸ (fiveQuarticPiIdeal L)) →ₗ[ℝ]
      (Form 5 ⧸ (fiveCubicQuinticIdeal L)) :=
  (fiveQuarticPiIdeal L).liftQ
    ((fiveCubicQuinticIdeal L).mkQ.comp
      (taggedCoordinateKoszulDotMap 4)) (by
        intro a ha
        rw [LinearMap.mem_ker]
        change (fiveCubicQuinticIdeal L).mkQ
          (taggedCoordinateKoszulDotMap 4 a) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [taggedCoordinateKoszulDotMap_apply]
        apply Submodule.sum_mem
        intro i _hi
        apply fiveCubicQuarticIdeal_linearProduct_le_quinticIdeal L
        exact formMul_mem_submoduleProduct
          (ha i (Set.mem_univ i)) Submodule.mem_top)

theorem fiveCubicQuotientKoszul_range_d3_le_ker_d2
    (L : Submodule ℝ (Form 3)) :
    LinearMap.range (fiveCubicQuotientKoszulD3 L) ≤
      LinearMap.ker (fiveCubicQuotientKoszulD2 L) := by
  rw [LinearMap.range_le_ker_iff]
  ext f
  change (fiveQuarticPiIdeal L).mkQ
    (taggedCoordinateKoszulCrossMap 3
      (taggedCoordinateKoszulScalarMap 2 f)) = 0
  rw [taggedCoordinateKoszulCrossMap_scalarMap_eq_zero]
  simp

theorem fiveCubicQuotientKoszul_range_d2_le_ker_d1
    (L : Submodule ℝ (Form 3)) :
    LinearMap.range (fiveCubicQuotientKoszulD2 L) ≤
      LinearMap.ker (fiveCubicQuotientKoszulD1 L) := by
  apply LinearMap.range_le_ker_iff.mpr
  apply LinearMap.ext
  intro abar
  induction abar using Submodule.Quotient.induction_on with
  | _ a =>
      change (fiveCubicQuinticIdeal L).mkQ
        (taggedCoordinateKoszulDotMap 4
          (taggedCoordinateKoszulCrossMap 3 a)) = 0
      rw [taggedCoordinateKoszulDotMap_crossMap_eq_zero]
      simp

/-- Every tagged quadric is a coordinate dot product with tagged linear
coefficients. -/
theorem taggedCoordinateKoszulDotMap_one_surjective :
    Function.Surjective (taggedCoordinateKoszulDotMap 1) := by
  have hspan : Submodule.span ℝ
      (Set.range taggedStandardLinearFamily) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card taggedStandardLinearFamily_linearIndependent,
      finrank_form_one]
    simp
  have hrangeIndexed : LinearMap.range
      (indexedFormMulMap (b := 1) taggedStandardLinearFamily) = ⊤ := by
    rw [← Submodule.map_top]
    rw [← Submodule.pi_top]
    rw [map_indexedFormMulMap_piSubmodule_eq_submoduleProduct,
      hspan, submoduleProduct_top_linears_eq_top]
  have hmaps : taggedCoordinateKoszulDotMap 1 =
      indexedFormMulMap (b := 1) taggedStandardLinearFamily := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    simp only [taggedCoordinateKoszulDotMap_apply,
      indexedFormMulMap_apply, formMul_val, Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [← LinearMap.range_eq_top, hmaps]
  exact hrangeIndexed

/-- An element of `L * S₂` is a coordinate dot product of a vector whose
three entries lie in `L * S₁`. -/
theorem exists_fiveQuarticPiIdeal_dot_eq_of_mem_fiveCubicQuinticIdeal
    (L : Submodule ℝ (Form 3)) {f : Form 5}
    (hf : f ∈ fiveCubicQuinticIdeal L) :
    ∃ t : Fin 3 → Form 4,
      t ∈ fiveQuarticPiIdeal L ∧
        taggedCoordinateKoszulDotMap 4 t = f := by
  refine Submodule.span_induction
    (p := fun (f : Form 5) _hf ↦
      ∃ t : Fin 3 → Form 4,
        t ∈ fiveQuarticPiIdeal L ∧
          taggedCoordinateKoszulDotMap 4 t = f)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨y, rfl⟩
    obtain ⟨s, hs⟩ :=
      taggedCoordinateKoszulDotMap_one_surjective (y.2 : Form 2)
    let t : Fin 3 → Form 4 := fun i ↦
      formMul (y.1 : Form 3) (s i)
    refine ⟨t, ?_, ?_⟩
    · intro i _hi
      exact formMul_mem_submoduleProduct y.1.2 Submodule.mem_top
    · apply Subtype.ext
      have hsval := congrArg Subtype.val hs
      change (∑ i : Fin 3,
        (y.1 : Form 3).1 * (s i).1 *
          (taggedStandardLinearFamily i).1) =
        (y.1 : Form 3).1 * (y.2 : Form 2).1
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      exact congrArg (fun p ↦ (y.1 : Form 3).1 * p) hsval
  · refine ⟨0, ?_, ?_⟩ <;> simp
  · intro f g _hf _hg
    rintro ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    refine ⟨s + t, (fiveQuarticPiIdeal L).add_mem hs ht, ?_⟩
    exact LinearMap.map_add (taggedCoordinateKoszulDotMap 4) s t
  · intro c f _hf
    rintro ⟨t, ht, rfl⟩
    refine ⟨c • t, (fiveQuarticPiIdeal L).smul_mem c ht, ?_⟩
    exact LinearMap.map_smul (taggedCoordinateKoszulDotMap 4) c t

/-- Exactness at the right-hand `A₄³` term of the quotient Koszul
strand. -/
theorem fiveCubicQuotientKoszul_range_d2_eq_ker_d1
    (L : Submodule ℝ (Form 3)) :
    LinearMap.range (fiveCubicQuotientKoszulD2 L) =
      LinearMap.ker (fiveCubicQuotientKoszulD1 L) := by
  apply le_antisymm
  · exact fiveCubicQuotientKoszul_range_d2_le_ker_d1 L
  · intro abar habar
    induction abar using Submodule.Quotient.induction_on with
    | _ a =>
        have hdotMem : taggedCoordinateKoszulDotMap 4 a ∈
            fiveCubicQuinticIdeal L := by
          rw [LinearMap.mem_ker] at habar
          change (fiveCubicQuinticIdeal L).mkQ
            (taggedCoordinateKoszulDotMap 4 a) = 0 at habar
          exact (Submodule.Quotient.mk_eq_zero _).mp habar
        obtain ⟨t, ht, htdot⟩ :=
          exists_fiveQuarticPiIdeal_dot_eq_of_mem_fiveCubicQuinticIdeal
            L hdotMem
        have hzero : taggedCoordinateKoszulDotMap 4 (a - t) = 0 := by
          rw [LinearMap.map_sub, htdot]
          simp
        obtain ⟨b, hb⟩ :=
          exists_taggedCoordinateKoszulCross_of_dot_eq_zero_four
            (a - t) hzero
        refine ⟨(fiveCubicPiIdeal L).mkQ b, ?_⟩
        change (fiveQuarticPiIdeal L).mkQ
          (taggedCoordinateKoszulCrossMap 3 b) =
            (fiveQuarticPiIdeal L).mkQ a
        rw [hb, LinearMap.map_sub]
        have htzero : (fiveQuarticPiIdeal L).mkQ t = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ht
        rw [htzero, sub_zero]

/-- The left homology of the quotient strand is exactly the quadratic socle
of the cubic space. -/
theorem fiveCubicQuotientKoszul_ker_d3_eq_quadraticSocle
    (L : Submodule ℝ (Form 3)) :
    LinearMap.ker (fiveCubicQuotientKoszulD3 L) =
      cubicSpaceQuadraticSocle L := by
  ext q
  rw [LinearMap.mem_ker]
  change (fiveCubicPiIdeal L).mkQ
    (taggedCoordinateKoszulScalarMap 2 q) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hq ell
    change (formMulLeft (b := 1) q) ell ∈ L
    rw [← taggedStandardLinearBasis.sum_repr ell, map_sum]
    apply Submodule.sum_mem
    intro i _hi
    rw [map_smul]
    apply L.smul_mem
    simpa only [taggedStandardLinearBasis_apply] using
      hq i (Set.mem_univ i)
  · intro hq i _hi
    exact hq (taggedStandardLinearFamily i)

theorem finrank_fiveCubicQuotientKoszul_cubicTerm
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5) :
    Module.finrank ℝ
      ((Fin 3 → Form 3) ⧸ (fiveCubicPiIdeal L)) = 15 := by
  have hquot := L.finrank_quotient_add_finrank
  have hLquot : Module.finrank ℝ (Form 3 ⧸ L) = 5 := by
    rw [finrank_form_three, hL] at hquot
    omega
  have hpi := LinearEquiv.finrank_eq
    (Submodule.quotientPi (fun _ : Fin 3 ↦ L))
  rw [Module.finrank_pi_fintype, hLquot] at hpi
  simpa [fiveCubicPiIdeal] using hpi

theorem finrank_fiveCubicQuotientKoszul_quarticTerm
    (L : Submodule ℝ (Form 3))
    (hshadow : Module.finrank ℝ (fiveCubicQuarticIdeal L) = 10) :
    Module.finrank ℝ
      ((Fin 3 → Form 4) ⧸ (fiveQuarticPiIdeal L)) = 15 := by
  have hquot := (fiveCubicQuarticIdeal L).finrank_quotient_add_finrank
  have hLquot : Module.finrank ℝ
      (Form 4 ⧸ (fiveCubicQuarticIdeal L)) = 5 := by
    rw [finrank_form_four, hshadow] at hquot
    omega
  have hpi := LinearEquiv.finrank_eq
    (Submodule.quotientPi
      (fun _ : Fin 3 ↦ fiveCubicQuarticIdeal L))
  rw [Module.finrank_pi_fintype, hLquot] at hpi
  simpa [fiveQuarticPiIdeal] using hpi

/-- The Euler characteristic of the quotient Koszul strand gives the exact
socle-corrected shadow bound.  This is the genuine complex behind the
otherwise numerically equivalent socle/defect bridge. -/
theorem finrank_fiveCubic_quadraticShadow_le_fifteen_add_socle
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
        15 + Module.finrank ℝ (cubicSpaceQuadraticSocle L) := by
  have hbudget : 6 ≤ Module.finrank ℝ
        (LinearMap.range (fiveCubicQuotientKoszulD1 L)) +
      Module.finrank ℝ
        (LinearMap.ker (fiveCubicQuotientKoszulD3 L)) := by
    apply six_le_finrank_range_add_finrank_leftKernel_of_koszul_strand
      (fiveCubicQuotientKoszulD3 L)
      (fiveCubicQuotientKoszulD2 L)
      (fiveCubicQuotientKoszulD1 L)
    · exact finrank_form_two
    · exact finrank_fiveCubicQuotientKoszul_cubicTerm L hL
    · apply finrank_fiveCubicQuotientKoszul_quarticTerm L
      exact hshadow
    · exact fiveCubicQuotientKoszul_range_d3_le_ker_d2 L
    · exact fiveCubicQuotientKoszul_range_d2_eq_ker_d1 L
  rw [fiveCubicQuotientKoszul_ker_d3_eq_quadraticSocle] at hbudget
  have hrangeLe : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) ≤
      Module.finrank ℝ
        (Form 5 ⧸ (fiveCubicQuinticIdeal L)) := by
    exact (LinearMap.range (fiveCubicQuotientKoszulD1 L)).finrank_le
  have hdim := (fiveCubicQuinticIdeal L).finrank_quotient_add_finrank
  rw [finrank_form_five] at hdim
  change Module.finrank ℝ (fiveCubicQuinticIdeal L) ≤
    15 + Module.finrank ℝ (cubicSpaceQuadraticSocle L)
  omega

/-- The degree-five coordinate-Koszul strand proves the sharp quadratic
shadow bound for a gcd-free five-plane of cubics with ten-dimensional linear
shadow. -/
theorem finrank_fiveCubic_quadraticShadow_le_sixteen_of_shadow_ten
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16 := by
  have hsocle : Module.finrank ℝ (cubicSpaceQuadraticSocle L) ≤ 1 :=
    finrank_cubicSpaceQuadraticSocle_le_one_of_noCommonLinearFactor
      L hL hnoCommon
  have hbound :=
    finrank_fiveCubic_quadraticShadow_le_fifteen_add_socle L hL hshadow
  omega

/-- The quotient Koszul complex supplies the basis-level socle/defect bridge
for every gcd-free five-cubic presentation. -/
theorem hasGcdFreeFiveCubicQuadraticSyzygySocleBridge :
    HasGcdFreeFiveCubicQuadraticSyzygySocleBridge := by
  intro u hu _hnoCommon hshadow r _hr
  let L : Submodule ℝ (Form 3) :=
    Submodule.span ℝ (Set.range u)
  have hL : Module.finrank ℝ L = 5 := by
    dsimp only [L]
    rw [finrank_span_eq_card hu]
    simp
  have hrangeOne : LinearMap.range
      (indexedFormMulMap (b := 1) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    dsimp only [L]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hLshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10 := by
    rw [← hrangeOne]
    exact hshadow
  have hbound :=
    finrank_fiveCubic_quadraticShadow_le_fifteen_add_socle
      L hL hLshadow
  apply
    (fiveCubicQuadraticSyzygySocleBridgeAt_iff_shadowBound u r).mpr
  have hrangeTwo : LinearMap.range
      (indexedFormMulMap (b := 2) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
    dsimp only [L]
    rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  rwa [hrangeTwo]

/-- Unconditional specialized five-cubic Gotzmann persistence. -/
theorem hasGcdFreeFiveCubicShadowTenPersistence :
    HasGcdFreeFiveCubicShadowTenPersistence := by
  intro L hL hnoCommon hshadow
  exact finrank_fiveCubic_quadraticShadow_le_sixteen_of_shadow_ten
    L hL hnoCommon hshadow

end TernarySextic
