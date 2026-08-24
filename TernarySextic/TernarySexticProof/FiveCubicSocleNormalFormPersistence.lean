import TernarySextic.TernarySexticProof.FiveCubicShadowElevenWeakPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The quadratic-socle normal form at shadow eleven

If a five-plane of cubics has a nonzero quadratic socle element `q`, choose
two complementary cubics `g`.  Its degree-four and degree-five products are
presented respectively by

`q * S₂ + g₀ * S₁ + g₁ * S₁`,

`q * S₃ + g₀ * S₂ + g₁ * S₂`.

A nonzero relation in the first presentation has three independent linear
prolongations in the second.  At least one of the two universal Koszul
relations between `q` and `g₀,g₁` is new.  This gives a four-dimensional
degree-five kernel and hence the required bound `22 - 4 = 18`.
-/

/-- The degree-four presentation attached to a quadric and two cubics. -/
def quadricCubicPairLinearPresentation
    (q : Form 2) (g : Fin 2 → Form 3) :
    (Form 2 × (Fin 2 → Form 1)) →ₗ[ℝ] Form 4 where
  toFun a := formMul q a.1 + ∑ i : Fin 2, formMul (g i) (a.2 i)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, formMul_add_right,
      Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      formMul_smul_right, RingHom.id_apply]
    rw [smul_add, Finset.smul_sum]

@[simp] theorem quadricCubicPairLinearPresentation_apply
    (q : Form 2) (g : Fin 2 → Form 3)
    (a : Form 2 × (Fin 2 → Form 1)) :
    quadricCubicPairLinearPresentation q g a =
      formMul q a.1 + ∑ i : Fin 2, formMul (g i) (a.2 i) := rfl

/-- The degree-five presentation attached to a quadric and two cubics. -/
def quadricCubicPairQuadraticPresentation
    (q : Form 2) (g : Fin 2 → Form 3) :
    (Form 3 × (Fin 2 → Form 2)) →ₗ[ℝ] Form 5 where
  toFun a := formMul q a.1 + ∑ i : Fin 2, formMul (g i) (a.2 i)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, formMul_add_right,
      Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      formMul_smul_right, RingHom.id_apply]
    rw [smul_add, Finset.smul_sum]

@[simp] theorem quadricCubicPairQuadraticPresentation_apply
    (q : Form 2) (g : Fin 2 → Form 3)
    (a : Form 3 × (Fin 2 → Form 2)) :
    quadricCubicPairQuadraticPresentation q g a =
      formMul q a.1 + ∑ i : Fin 2, formMul (g i) (a.2 i) := rfl

/-- Prolong a degree-four relation by one linear form. -/
def quadricCubicPairRelationProlongation
    (r : Form 2 × (Fin 2 → Form 1)) :
    Form 1 →ₗ[ℝ] (Form 3 × (Fin 2 → Form 2)) where
  toFun ell := (formMul r.1 ell, fun i ↦ formMul (r.2 i) ell)
  map_add' ell m := by
    ext <;> simp [formMul_add_right]
  map_smul' c ell := by
    ext <;> simp [formMul_smul_right]

@[simp] theorem quadricCubicPairRelationProlongation_apply_fst
    (r : Form 2 × (Fin 2 → Form 1)) (ell : Form 1) :
    (quadricCubicPairRelationProlongation r ell).1 =
      formMul r.1 ell := rfl

@[simp] theorem quadricCubicPairRelationProlongation_apply_snd
    (r : Form 2 × (Fin 2 → Form 1)) (ell : Form 1) (i : Fin 2) :
    (quadricCubicPairRelationProlongation r ell).2 i =
      formMul (r.2 i) ell := rfl

theorem quadricCubicPairRelationProlongation_mem_quadraticKernel
    (q : Form 2) (g : Fin 2 → Form 3)
    (r : LinearMap.ker (quadricCubicPairLinearPresentation q g))
    (ell : Form 1) :
    quadricCubicPairRelationProlongation r.1 ell ∈
      LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
  rw [LinearMap.mem_ker]
  have hr := congrArg Subtype.val
    (LinearMap.mem_ker.mp r.2)
  simp only [quadricCubicPairLinearPresentation_apply, Submodule.coe_zero,
    Submodule.coe_add, Submodule.coe_sum, formMul_val] at hr
  apply Subtype.ext
  simp only [quadricCubicPairQuadraticPresentation_apply,
    quadricCubicPairRelationProlongation_apply_fst,
    quadricCubicPairRelationProlongation_apply_snd,
    Submodule.coe_add, Submodule.coe_sum, formMul_val, Submodule.coe_zero]
  calc
    q.1 * (r.1.1.1 * ell.1) +
        ∑ i : Fin 2, (g i).1 * ((r.1.2 i).1 * ell.1) =
      (q.1 * r.1.1.1 +
        ∑ i : Fin 2, (g i).1 * (r.1.2 i).1) * ell.1 := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          ring
    _ = 0 := by rw [hr, zero_mul]

/-- A nonzero displayed relation has three independent linear
prolongations. -/
theorem quadricCubicPairRelationProlongation_injective
    {r : Form 2 × (Fin 2 → Form 1)} (hr : r ≠ 0) :
    Function.Injective (quadricCubicPairRelationProlongation r) := by
  intro ell m hem
  by_cases hr₀ : r.1 ≠ 0
  · apply formMulLeft_injective hr₀
    exact congrArg Prod.fst hem
  · have hrPair : r.2 ≠ 0 := by
      intro hz
      apply hr
      apply Prod.ext
      · simpa using not_ne_iff.mp hr₀
      · exact hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hrPair
    apply formMulLeft_injective hi
    exact congrFun (congrArg Prod.snd hem) i

/-- The Koszul relation between `q` and the first complementary cubic. -/
def quadricCubicPairKoszulZero (q : Form 2) (g : Fin 2 → Form 3) :
    Form 3 × (Fin 2 → Form 2) :=
  (g 0, ![-q, 0])

/-- The Koszul relation between `q` and the second complementary cubic. -/
def quadricCubicPairKoszulOne (q : Form 2) (g : Fin 2 → Form 3) :
    Form 3 × (Fin 2 → Form 2) :=
  (g 1, ![0, -q])

theorem quadricCubicPairKoszulZero_mem_quadraticKernel
    (q : Form 2) (g : Fin 2 → Form 3) :
    quadricCubicPairKoszulZero q g ∈
      LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [quadricCubicPairKoszulZero, Fin.sum_univ_two]
  ring

theorem quadricCubicPairKoszulOne_mem_quadraticKernel
    (q : Form 2) (g : Fin 2 → Form 3) :
    quadricCubicPairKoszulOne q g ∈
      LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [quadricCubicPairKoszulOne, Fin.sum_univ_two]
  ring

/-- The two universal Koszul relations cannot both be linear
prolongations of one nonzero degree-four relation. -/
theorem not_both_quadricCubicPairKoszul_mem_relationProlongation
    {q : Form 2} {g : Fin 2 → Form 3}
    (hq : q ≠ 0) (hg : ∀ i, g i ≠ 0)
    (r : LinearMap.ker (quadricCubicPairLinearPresentation q g))
    (hr : (r : Form 2 × (Fin 2 → Form 1)) ≠ 0) :
    ¬ (quadricCubicPairKoszulZero q g ∈
          LinearMap.range (quadricCubicPairRelationProlongation r.1) ∧
        quadricCubicPairKoszulOne q g ∈
          LinearMap.range (quadricCubicPairRelationProlongation r.1)) := by
  rintro ⟨⟨ell, hellEq⟩, ⟨m, hmEq⟩⟩
  have hell : ell ≠ 0 := by
    intro hellZero
    have hfst := congrArg Prod.fst hellEq
    have : g 0 = 0 := by
      simpa [quadricCubicPairKoszulZero, hellZero] using hfst.symm
    exact hg 0 this
  have hm : m ≠ 0 := by
    intro hmZero
    have hfst := congrArg Prod.fst hmEq
    have : g 1 = 0 := by
      simpa [quadricCubicPairKoszulOne, hmZero] using hfst.symm
    exact hg 1 this
  have hrSecondOne : r.1.2 1 = 0 := by
    apply formMulRight_injective hell
    have hsnd := congrFun (congrArg Prod.snd hellEq) 1
    simpa [quadricCubicPairKoszulZero, formMulRight] using hsnd
  have hrSecondZero : r.1.2 0 = 0 := by
    apply formMulRight_injective hm
    have hsnd := congrFun (congrArg Prod.snd hmEq) 0
    simpa [quadricCubicPairKoszulOne, formMulRight] using hsnd
  have hrFirst : r.1.1 = 0 := by
    apply formMulLeft_injective hq
    have hrel := LinearMap.mem_ker.mp r.2
    apply Subtype.ext
    have hrelVal := congrArg Subtype.val hrel
    simp only [quadricCubicPairLinearPresentation_apply,
      Submodule.coe_add, Submodule.coe_sum, formMul_val,
      Submodule.coe_zero] at hrelVal
    simpa [formMulLeft, Fin.sum_univ_two, hrSecondZero, hrSecondOne]
      using hrelVal
  apply hr
  apply Prod.ext
  · exact hrFirst
  · funext i
    fin_cases i
    · exact hrSecondZero
    · exact hrSecondOne

/-- A nonzero degree-four relation, together with one of the two universal
Koszul relations, supplies at least four independent degree-five
relations. -/
theorem four_le_finrank_quadricCubicPairQuadraticPresentation_kernel
    {q : Form 2} {g : Fin 2 → Form 3}
    (hq : q ≠ 0) (hg : ∀ i, g i ≠ 0)
    (r : LinearMap.ker (quadricCubicPairLinearPresentation q g))
    (hr : (r : Form 2 × (Fin 2 → Form 1)) ≠ 0) :
    4 ≤ Module.finrank ℝ
      (LinearMap.ker (quadricCubicPairQuadraticPresentation q g)) := by
  let P := quadricCubicPairRelationProlongation r.1
  let R := LinearMap.range P
  have hRdim : Module.finrank ℝ R = 3 := by
    rw [LinearMap.finrank_range_of_inj
      (quadricCubicPairRelationProlongation_injective hr), finrank_form_one]
  have hRle : R ≤
      LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
    rintro _ ⟨ell, rfl⟩
    exact quadricCubicPairRelationProlongation_mem_quadraticKernel q g r ell
  have hnotBoth :=
    not_both_quadricCubicPairKoszul_mem_relationProlongation hq hg r hr
  rcases not_and_or.mp hnotBoth with hk | hk
  · let k := quadricCubicPairKoszulZero q g
    have hkNe : k ≠ 0 := by
      intro hz
      have := congrArg Prod.fst hz
      exact hg 0 (by simpa [k, quadricCubicPairKoszulZero] using this)
    have hdisjoint : Disjoint R (ℝ ∙ k) :=
      Submodule.disjoint_span_singleton_of_notMem hk
    have hsupLe : R ⊔ (ℝ ∙ k) ≤
        LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
      apply sup_le hRle
      apply (Submodule.span_singleton_le_iff_mem k _).mpr
      exact quadricCubicPairKoszulZero_mem_quadraticKernel q g
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq R (ℝ ∙ k)
    rw [hdisjoint.eq_bot, finrank_bot, add_zero, hRdim,
      finrank_span_singleton hkNe] at hgrass
    have hmono := Submodule.finrank_mono hsupLe
    omega
  · let k := quadricCubicPairKoszulOne q g
    have hkNe : k ≠ 0 := by
      intro hz
      have := congrArg Prod.fst hz
      exact hg 1 (by simpa [k, quadricCubicPairKoszulOne] using this)
    have hdisjoint : Disjoint R (ℝ ∙ k) :=
      Submodule.disjoint_span_singleton_of_notMem hk
    have hsupLe : R ⊔ (ℝ ∙ k) ≤
        LinearMap.ker (quadricCubicPairQuadraticPresentation q g) := by
      apply sup_le hRle
      apply (Submodule.span_singleton_le_iff_mem k _).mpr
      exact quadricCubicPairKoszulOne_mem_quadraticKernel q g
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq R (ℝ ∙ k)
    rw [hdisjoint.eq_bot, finrank_bot, add_zero, hRdim,
      finrank_span_singleton hkNe] at hgrass
    have hmono := Submodule.finrank_mono hsupLe
    omega

/-- In the explicit socle normal form, shadow eleven forces quadratic
shadow at most eighteen. -/
theorem finrank_quadricCubicPairQuadraticPresentation_le_eighteen
    {q : Form 2} {g : Fin 2 → Form 3}
    (hq : q ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hlinear : Module.finrank ℝ
      (LinearMap.range (quadricCubicPairLinearPresentation q g)) = 11) :
    Module.finrank ℝ
      (LinearMap.range (quadricCubicPairQuadraticPresentation q g)) ≤ 18 := by
  have hlinDim :=
    (quadricCubicPairLinearPresentation q g).finrank_range_add_finrank_ker
  have hlinDomain : Module.finrank ℝ
      (Form 2 × (Fin 2 → Form 1)) = 12 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      finrank_form_two, finrank_form_one]
    norm_num
  rw [hlinDomain, hlinear] at hlinDim
  have hkerPos : 0 < Module.finrank ℝ
      (LinearMap.ker (quadricCubicPairLinearPresentation q g)) := by omega
  obtain ⟨r, hr⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero
      (R := ℝ)
      (M := LinearMap.ker (quadricCubicPairLinearPresentation q g))).mp
      hkerPos
  have hrCoe : (r : Form 2 × (Fin 2 → Form 1)) ≠ 0 := by
    intro hz
    exact hr (Subtype.ext hz)
  have hquadKer : 4 ≤ Module.finrank ℝ
      (LinearMap.ker (quadricCubicPairQuadraticPresentation q g)) :=
    four_le_finrank_quadricCubicPairQuadraticPresentation_kernel
      hq hg r hrCoe
  have hquadDim :=
    (quadricCubicPairQuadraticPresentation q g).finrank_range_add_finrank_ker
  have hquadDomain : Module.finrank ℝ
      (Form 3 × (Fin 2 → Form 2)) = 22 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      finrank_form_three, finrank_form_two]
    norm_num
  rw [hquadDomain] at hquadDim
  omega

/-! ## Passing from a nonzero socle element to the explicit presentation -/

/-- Every cubic is a coordinate dot product with quadratic coefficients. -/
theorem taggedCoordinateKoszulDotMap_two_surjective :
    Function.Surjective (taggedCoordinateKoszulDotMap 2) := by
  have hspan : Submodule.span ℝ
      (Set.range taggedStandardLinearFamily) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card taggedStandardLinearFamily_linearIndependent,
      finrank_form_one]
    simp
  have hrangeIndexed : LinearMap.range
      (indexedFormMulMap (b := 2) taggedStandardLinearFamily) = ⊤ := by
    rw [← Submodule.map_top]
    rw [← Submodule.pi_top]
    rw [map_indexedFormMulMap_piSubmodule_eq_submoduleProduct,
      hspan, submoduleProduct_top_linear_quadratic_eq_top]
  have hmaps : taggedCoordinateKoszulDotMap 2 =
      indexedFormMulMap (b := 2) taggedStandardLinearFamily := by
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

/-- A quadratic socle element times an arbitrary quadric belongs to the
linear shadow. -/
theorem formMul_socle_quadric_mem_linearProduct
    (L : Submodule ℝ (Form 3)) (q : Form 2)
    (hq : q ∈ cubicSpaceQuadraticSocle L) (a : Form 2) :
    formMul q a ∈ submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
  obtain ⟨s, hs⟩ := taggedCoordinateKoszulDotMap_one_surjective a
  have hsum : ∑ i : Fin 3,
      formMul (formMul q (taggedStandardLinearFamily i)) (s i) =
        formMul q a := by
    apply Subtype.ext
    have hsval := congrArg Subtype.val hs
    simp only [taggedCoordinateKoszulDotMap_apply, Submodule.coe_sum,
      formMul_val] at hsval ⊢
    rw [← hsval]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _hi
  exact formMul_mem_submoduleProduct
    (hq (taggedStandardLinearFamily i)) Submodule.mem_top

/-- A quadratic socle element times an arbitrary cubic belongs to the
quadratic shadow. -/
theorem formMul_socle_cubic_mem_quadraticProduct
    (L : Submodule ℝ (Form 3)) (q : Form 2)
    (hq : q ∈ cubicSpaceQuadraticSocle L) (a : Form 3) :
    formMul q a ∈ submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
  obtain ⟨s, hs⟩ := taggedCoordinateKoszulDotMap_two_surjective a
  have hsum : ∑ i : Fin 3,
      formMul (formMul q (taggedStandardLinearFamily i)) (s i) =
        formMul q a := by
    apply Subtype.ext
    have hsval := congrArg Subtype.val hs
    simp only [taggedCoordinateKoszulDotMap_apply, Submodule.coe_sum,
      formMul_val] at hsval ⊢
    rw [← hsval]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _hi
  exact formMul_mem_submoduleProduct
    (hq (taggedStandardLinearFamily i)) Submodule.mem_top

/-- The explicit degree-four presentation is the linear shadow of its
socle normal-form cubic space. -/
theorem quadricCubicPairLinearPresentation_range_eq_product
    (L : Submodule ℝ (Form 3)) (q : Form 2) (g : Fin 2 → Form 3)
    (hq : q ∈ cubicSpaceQuadraticSocle L)
    (hg : ∀ i, g i ∈ L)
    (hdecomp : LinearMap.range (formMulLeft (b := 1) q) ⊔
        Submodule.span ℝ (Set.range g) = L) :
    LinearMap.range (quadricCubicPairLinearPresentation q g) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    apply (submoduleProduct L (⊤ : Submodule ℝ (Form 1))).add_mem
    · exact formMul_socle_quadric_mem_linearProduct L q hq a.1
    · apply Submodule.sum_mem
      intro i _hi
      exact formMul_mem_submoduleProduct (hg i) Submodule.mem_top
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    have hzDecomp : (z.1 : Form 3) ∈
        LinearMap.range (formMulLeft (b := 1) q) ⊔
          Submodule.span ℝ (Set.range g) := by
      rw [hdecomp]
      exact z.1.2
    rcases Submodule.mem_sup.mp hzDecomp with
      ⟨y, hy, w, hw, hyw⟩
    obtain ⟨ell, hell⟩ := hy
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hw
    refine ⟨(formMul ell (z.2 : Form 1),
      fun i ↦ c i • (z.2 : Form 1)), ?_⟩
    apply Subtype.ext
    have hellVal := congrArg Subtype.val hell
    have hcVal := congrArg Subtype.val hc
    have hywVal := congrArg Subtype.val hyw
    have hellVal' : q.1 * ell.1 = y.1 := by
      simpa [formMulLeft, formMul] using hellVal
    have hcVal' : ∑ i : Fin 2,
        MvPolynomial.C (c i) * (g i).1 = w.1 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul] using hcVal
    have hywVal' : y.1 + w.1 = (z.1 : Form 3).1 := by
      simpa using hywVal
    simp only [quadricCubicPairLinearPresentation_apply,
      Submodule.coe_add, Submodule.coe_sum, formMul_val,
      Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    change q.1 * (ell.1 * (z.2 : Form 1).1) +
        ∑ i : Fin 2, (g i).1 *
          (MvPolynomial.C (c i) * (z.2 : Form 1).1) =
      (z.1 : Form 3).1 * (z.2 : Form 1).1
    calc
      q.1 * (ell.1 * (z.2 : Form 1).1) +
          ∑ i : Fin 2, (g i).1 *
            (MvPolynomial.C (c i) * (z.2 : Form 1).1) =
        (q.1 * ell.1 +
          ∑ i : Fin 2, MvPolynomial.C (c i) * (g i).1) *
            (z.2 : Form 1).1 := by
              rw [add_mul, Finset.sum_mul]
              apply congrArg₂ (fun a b ↦ a + b)
              · ring
              · apply Finset.sum_congr rfl
                intro i _hi
                ring
      _ = (z.1 : Form 3).1 * (z.2 : Form 1).1 := by
        rw [hellVal', hcVal', hywVal']

/-- The explicit degree-five presentation is the quadratic shadow of its
socle normal-form cubic space. -/
theorem quadricCubicPairQuadraticPresentation_range_eq_product
    (L : Submodule ℝ (Form 3)) (q : Form 2) (g : Fin 2 → Form 3)
    (hq : q ∈ cubicSpaceQuadraticSocle L)
    (hg : ∀ i, g i ∈ L)
    (hdecomp : LinearMap.range (formMulLeft (b := 1) q) ⊔
        Submodule.span ℝ (Set.range g) = L) :
    LinearMap.range (quadricCubicPairQuadraticPresentation q g) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    apply (submoduleProduct L (⊤ : Submodule ℝ (Form 2))).add_mem
    · exact formMul_socle_cubic_mem_quadraticProduct L q hq a.1
    · apply Submodule.sum_mem
      intro i _hi
      exact formMul_mem_submoduleProduct (hg i) Submodule.mem_top
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    have hzDecomp : (z.1 : Form 3) ∈
        LinearMap.range (formMulLeft (b := 1) q) ⊔
          Submodule.span ℝ (Set.range g) := by
      rw [hdecomp]
      exact z.1.2
    rcases Submodule.mem_sup.mp hzDecomp with
      ⟨y, hy, w, hw, hyw⟩
    obtain ⟨ell, hell⟩ := hy
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hw
    refine ⟨(formMul ell (z.2 : Form 2),
      fun i ↦ c i • (z.2 : Form 2)), ?_⟩
    apply Subtype.ext
    have hellVal := congrArg Subtype.val hell
    have hcVal := congrArg Subtype.val hc
    have hywVal := congrArg Subtype.val hyw
    have hellVal' : q.1 * ell.1 = y.1 := by
      simpa [formMulLeft, formMul] using hellVal
    have hcVal' : ∑ i : Fin 2,
        MvPolynomial.C (c i) * (g i).1 = w.1 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul] using hcVal
    have hywVal' : y.1 + w.1 = (z.1 : Form 3).1 := by
      simpa using hywVal
    simp only [quadricCubicPairQuadraticPresentation_apply,
      Submodule.coe_add, Submodule.coe_sum, formMul_val,
      Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    change q.1 * (ell.1 * (z.2 : Form 2).1) +
        ∑ i : Fin 2, (g i).1 *
          (MvPolynomial.C (c i) * (z.2 : Form 2).1) =
      (z.1 : Form 3).1 * (z.2 : Form 2).1
    calc
      q.1 * (ell.1 * (z.2 : Form 2).1) +
          ∑ i : Fin 2, (g i).1 *
            (MvPolynomial.C (c i) * (z.2 : Form 2).1) =
        (q.1 * ell.1 +
          ∑ i : Fin 2, MvPolynomial.C (c i) * (g i).1) *
            (z.2 : Form 2).1 := by
              rw [add_mul, Finset.sum_mul]
              apply congrArg₂ (fun a b ↦ a + b)
              · ring
              · apply Finset.sum_congr rfl
                intro i _hi
                ring
      _ = (z.1 : Form 3).1 * (z.2 : Form 2).1 := by
        rw [hellVal', hcVal', hywVal']

/-- A five-plane with a nonzero quadratic socle and linear shadow eleven
has quadratic shadow at most eighteen.  No gcd hypothesis is needed in
this branch. -/
theorem finrank_fiveCubic_quadraticShadow_le_eighteen_of_socle_ne_bot
    (L : Submodule ℝ (Form 3))
    (hL : Module.finrank ℝ L = 5)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11)
    (hsocle : cubicSpaceQuadraticSocle L ≠ ⊥) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 18 := by
  obtain ⟨q, hqSocle, hq⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hsocle
  let qMul : Form 1 →ₗ[ℝ] Form 3 := formMulLeft q
  let Q : Submodule ℝ (Form 3) := LinearMap.range qMul
  have hqMulInj : Function.Injective qMul := formMulLeft_injective hq
  have hQdim : Module.finrank ℝ Q = 3 := by
    rw [show Q = LinearMap.range qMul by rfl]
    rw [LinearMap.finrank_range_of_inj hqMulInj]
    exact finrank_form_one
  have hQleL : Q ≤ L := by
    rintro _ ⟨ell, rfl⟩
    exact hqSocle ell
  have hQltL : Q < L := by
    refine lt_of_le_of_ne hQleL ?_
    intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 3) ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ Q = Module.finrank ℝ L at hdim
    rw [hQdim, hL] at hdim
    omega
  obtain ⟨f, hfL, hfQ⟩ := SetLike.exists_of_lt hQltL
  have hfne : f ≠ 0 := by
    intro hfzero
    apply hfQ
    rw [hfzero]
    exact Q.zero_mem
  let Qf : Submodule ℝ (Form 3) := Q ⊔ ℝ ∙ f
  have hQfDim : Module.finrank ℝ Qf = 4 := by
    have hdis : Disjoint Q (ℝ ∙ f) :=
      Submodule.disjoint_span_singleton_of_notMem hfQ
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Q (ℝ ∙ f)
    rw [hdis.eq_bot, finrank_bot,
      finrank_span_singleton hfne, hQdim] at hdim
    simpa [Qf] using hdim
  have hQfLeL : Qf ≤ L := by
    apply sup_le hQleL
    exact (Submodule.span_singleton_le_iff_mem f L).mpr hfL
  have hQfltL : Qf < L := by
    refine lt_of_le_of_ne hQfLeL ?_
    intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 3) ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ Qf = Module.finrank ℝ L at hdim
    rw [hQfDim, hL] at hdim
    omega
  obtain ⟨g₁, hg₁L, hg₁Qf⟩ := SetLike.exists_of_lt hQfltL
  have hg₁ne : g₁ ≠ 0 := by
    intro hz
    apply hg₁Qf
    rw [hz]
    exact Qf.zero_mem
  let g : Fin 2 → Form 3 := ![f, g₁]
  let W : Submodule ℝ (Form 3) :=
    Submodule.span ℝ (Set.range g)
  let P : Submodule ℝ (Form 3) := Q ⊔ W
  have hPleL : P ≤ L := by
    apply sup_le hQleL
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hfL
    · exact hg₁L
  have hLleP : L ≤ P := by
    have hQfLeP : Qf ≤ P := by
      apply sup_le_sup
      · exact le_rfl
      · exact (Submodule.span_singleton_le_iff_mem f W).mpr
          (Submodule.subset_span ⟨0, rfl⟩)
    have hg₁P : g₁ ∈ P := by
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact ⟨1, rfl⟩
    have hQfg : Qf ⊔ ℝ ∙ g₁ ≤ P :=
      sup_le hQfLeP
        ((Submodule.span_singleton_le_iff_mem g₁ P).mpr hg₁P)
    have hdis : Disjoint Qf (ℝ ∙ g₁) :=
      Submodule.disjoint_span_singleton_of_notMem hg₁Qf
    have hdim :=
      Submodule.finrank_sup_add_finrank_inf_eq Qf (ℝ ∙ g₁)
    rw [hdis.eq_bot, finrank_bot,
      finrank_span_singleton hg₁ne, hQfDim] at hdim
    let Qfg : Submodule ℝ (Form 3) := Qf ⊔ ℝ ∙ g₁
    have hQfgDim : Module.finrank ℝ Qfg = 5 := by
      dsimp only [Qfg]
      omega
    have hPdimLower : 5 ≤ Module.finrank ℝ P := by
      calc
        5 = Module.finrank ℝ Qfg := hQfgDim.symm
        _ ≤ Module.finrank ℝ P := Submodule.finrank_mono (by
          simpa [Qfg] using hQfg)
    have hPdimUpper : Module.finrank ℝ P ≤ 5 := by
      rw [← hL]
      exact Submodule.finrank_mono hPleL
    have hPeqL : P = L := by
      apply Submodule.eq_of_le_of_finrank_eq hPleL
      rw [hL]
      omega
    rw [hPeqL]
  have hPeqL : P = L := le_antisymm hPleL hLleP
  have hgMem : ∀ i, g i ∈ L := by
    intro i
    fin_cases i
    · exact hfL
    · exact hg₁L
  have hgNe : ∀ i, g i ≠ 0 := by
    intro i
    fin_cases i
    · exact hfne
    · exact hg₁ne
  have hnormal : LinearMap.range (formMulLeft (b := 1) q) ⊔
      Submodule.span ℝ (Set.range g) = L := by
    simpa [P, Q, W, qMul] using hPeqL
  have hlinearRange :=
    quadricCubicPairLinearPresentation_range_eq_product
      L q g hqSocle hgMem hnormal
  have hlinear : Module.finrank ℝ
      (LinearMap.range (quadricCubicPairLinearPresentation q g)) = 11 := by
    rw [hlinearRange]
    exact hshadow
  have hbound :=
    finrank_quadricCubicPairQuadraticPresentation_le_eighteen
      hq hgNe hlinear
  rw [quadricCubicPairQuadraticPresentation_range_eq_product
    L q g hqSocle hgMem hnormal] at hbound
  exact hbound

/-! ## The strict middle-homology formulation -/

/-- Every quintic is a coordinate dot product with quartic coefficients. -/
theorem taggedCoordinateKoszulDotMap_four_surjective :
    Function.Surjective (taggedCoordinateKoszulDotMap 4) := by
  have hspan : Submodule.span ℝ
      (Set.range taggedStandardLinearFamily) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card taggedStandardLinearFamily_linearIndependent,
      finrank_form_one]
    simp
  have hrangeIndexed : LinearMap.range
      (indexedFormMulMap (b := 4) taggedStandardLinearFamily) = ⊤ := by
    rw [← Submodule.map_top]
    rw [← Submodule.pi_top]
    rw [map_indexedFormMulMap_piSubmodule_eq_submoduleProduct,
      hspan, submoduleProduct_top_eq_top 1 4]
  have hmaps : taggedCoordinateKoszulDotMap 4 =
      indexedFormMulMap (b := 4) taggedStandardLinearFamily := by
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

/-- The last arrow of the quotient Koszul strand is onto. -/
theorem fiveCubicQuotientKoszulD1_surjective
    (L : Submodule ℝ (Form 3)) :
    Function.Surjective (fiveCubicQuotientKoszulD1 L) := by
  intro fbar
  induction fbar using Submodule.Quotient.induction_on with
  | _ f =>
      obtain ⟨a, ha⟩ := taggedCoordinateKoszulDotMap_four_surjective f
      refine ⟨(fiveQuarticPiIdeal L).mkQ a, ?_⟩
      change (fiveCubicQuinticIdeal L).mkQ
        (taggedCoordinateKoszulDotMap 4 a) =
          (fiveCubicQuinticIdeal L).mkQ f
      rw [ha]

/-- The nonzero-socle normal form supplies the strict middle Koszul class
required by `HasGcdFreeFiveCubicShadowElevenSocleMiddleGain`. -/
theorem hasGcdFreeFiveCubicShadowElevenSocleMiddleGain :
    HasGcdFreeFiveCubicShadowElevenSocleMiddleGain := by
  intro L hL hnoCommon hshadow hsocle
  have hsocleLe : Module.finrank ℝ (cubicSpaceQuadraticSocle L) ≤ 1 :=
    finrank_cubicSpaceQuadraticSocle_le_one_of_noCommonLinearFactor
      L hL hnoCommon
  have hsoclePos : 0 < Module.finrank ℝ
      (cubicSpaceQuadraticSocle L) := by
    rw [Module.finrank_pos_iff
      (R := ℝ) (M := cubicSpaceQuadraticSocle L)]
    exact Submodule.nontrivial_iff_ne_bot.mpr hsocle
  have hsocleDim : Module.finrank ℝ
      (cubicSpaceQuadraticSocle L) = 1 := by omega
  have hd₃ := (fiveCubicQuotientKoszulD3 L).finrank_range_add_finrank_ker
  rw [fiveCubicQuotientKoszul_ker_d3_eq_quadraticSocle,
    finrank_form_two, hsocleDim] at hd₃
  have hrange₃Dim : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD3 L)) = 5 := by omega
  have hproduct :=
    finrank_fiveCubic_quadraticShadow_le_eighteen_of_socle_ne_bot
      L hL hshadow hsocle
  have hquotDim := (fiveCubicQuinticIdeal L).finrank_quotient_add_finrank
  rw [finrank_form_five] at hquotDim
  have hquotLower : 3 ≤ Module.finrank ℝ
      (Form 5 ⧸ fiveCubicQuinticIdeal L) := by
    change Module.finrank ℝ (fiveCubicQuinticIdeal L) ≤ 18 at hproduct
    omega
  have hrange₁Dim : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) =
        Module.finrank ℝ (Form 5 ⧸ fiveCubicQuinticIdeal L) := by
    rw [LinearMap.range_eq_top.mpr
      (fiveCubicQuotientKoszulD1_surjective L), finrank_top]
  have hrange₁Lower : 3 ≤ Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD1 L)) := by
    rw [hrange₁Dim]
    exact hquotLower
  have hd₁ := (fiveCubicQuotientKoszulD1 L).finrank_range_add_finrank_ker
  have hC₁ : Module.finrank ℝ
      ((Fin 3 → Form 4) ⧸ fiveQuarticPiIdeal L) = 12 :=
    finrank_fiveCubicQuotientKoszul_quarticTerm_of_shadow_eleven
      L hshadow
  rw [hC₁] at hd₁
  have hker₁Upper : Module.finrank ℝ
      (LinearMap.ker (fiveCubicQuotientKoszulD1 L)) ≤ 9 := by omega
  have hrange₂Upper : Module.finrank ℝ
      (LinearMap.range (fiveCubicQuotientKoszulD2 L)) ≤ 9 := by
    rw [fiveCubicQuotientKoszul_range_d2_eq_ker_d1 L]
    exact hker₁Upper
  have hd₂ := (fiveCubicQuotientKoszulD2 L).finrank_range_add_finrank_ker
  have hC₂ : Module.finrank ℝ
      ((Fin 3 → Form 3) ⧸ fiveCubicPiIdeal L) = 15 :=
    finrank_fiveCubicQuotientKoszul_cubicTerm L hL
  rw [hC₂] at hd₂
  have hker₂Lower : 6 ≤ Module.finrank ℝ
      (LinearMap.ker (fiveCubicQuotientKoszulD2 L)) := by omega
  apply Submodule.lt_of_le_of_finrank_lt_finrank
    (fiveCubicQuotientKoszul_range_d3_le_ker_d2 L)
  rw [hrange₃Dim]
  omega

/-- Unconditional gcd-free weak persistence at linear shadow eleven. -/
theorem hasGcdFreeFiveCubicShadowElevenWeakPersistence :
    HasGcdFreeFiveCubicShadowElevenWeakPersistence :=
  hasGcdFreeFiveCubicShadowElevenWeakPersistence_of_socleMiddleGain
    hasGcdFreeFiveCubicShadowElevenSocleMiddleGain

end TernarySextic
