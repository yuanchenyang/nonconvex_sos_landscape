import TernarySextic.TernarySexticProof.LinearMatrixRankOne
import TernarySextic.TernarySexticProof.ProductSpaces
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct
import TernarySextic.TernarySexticProof.FlatLefschetz33
import TernarySextic.TernarySexticProof.BinaryProductDimensions

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Persistence for three quadrics with seven-dimensional shadow

Three independent quadrics whose linear product has dimension seven have
two independent linear syzygies.  Their six linear multiples remain
independent quadratic syzygies: a relation between the two syzygy rows
would either make the rows scalar-dependent or produce a constant syzygy
among the three original quadrics.  Rank-nullity then bounds the quadratic
shadow by twelve.
-/

/-- Multiply two displayed linear-syzygy rows by two arbitrary linear
coefficients, coordinate by coordinate. -/
def twoLinearSyzygyProductMap
    (u : Fin 3 → Form 2)
    (r : Fin 2 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    (Fin 2 → Form 1) →ₗ[ℝ] (Fin 3 → Form 2) where
  toFun s i := ∑ j : Fin 2, formMul ((r j).1 i) (s j)
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, formMul_add_right]
    rw [← Finset.sum_add_distrib]
  map_smul' c s := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, formMul_smul_right]
    rw [← Finset.smul_sum]

@[simp] theorem twoLinearSyzygyProductMap_apply
    (u : Fin 3 → Form 2)
    (r : Fin 2 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 2 → Form 1) (i : Fin 3) :
    twoLinearSyzygyProductMap u r s i =
      ∑ j : Fin 2, formMul ((r j).1 i) (s j) := rfl

/-- Every product of a linear syzygy by a linear coefficient is a
quadratic syzygy. -/
theorem twoLinearSyzygyProductMap_mem_quadraticKernel
    (u : Fin 3 → Form 2)
    (r : Fin 2 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 2 → Form 1) :
    twoLinearSyzygyProductMap u r s ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  rw [LinearMap.mem_ker]
  have hr0Form := LinearMap.mem_ker.mp (r 0).2
  have hr1Form := LinearMap.mem_ker.mp (r 1).2
  rw [indexedFormMulMap_apply, Fin.sum_univ_three] at hr0Form hr1Form
  have hr0 := congrArg Subtype.val hr0Form
  have hr1 := congrArg Subtype.val hr1Form
  simp only [formMul, Submodule.coe_add, Submodule.coe_zero] at hr0 hr1
  rw [indexedFormMulMap_apply, Fin.sum_univ_three]
  simp only [twoLinearSyzygyProductMap_apply, Fin.sum_univ_two]
  apply Subtype.ext
  simp only [formMul, Submodule.coe_add, Submodule.coe_zero]
  linear_combination (s 0).1 * hr0 + (s 1).1 * hr1

/-- Two independent linear syzygy rows have six independent products by
linear forms, provided the original three quadrics are independent. -/
theorem twoLinearSyzygyProductMap_injective
    {u : Fin 3 → Form 2} (hu : LinearIndependent ℝ u)
    {r : Fin 2 → LinearMap.ker (indexedFormMulMap (b := 1) u)}
    (hr : LinearIndependent ℝ r) :
    Function.Injective (twoLinearSyzygyProductMap u r) := by
  intro s t hst
  let v : Fin 2 → Form 1 := s - t
  have hvMap : twoLinearSyzygyProductMap u r v = 0 := by
    dsimp only [v]
    rw [map_sub, hst, sub_self]
  have hvrel : ∀ i : Fin 3,
      formMul ((r 0).1 i) (v 0) +
        formMul ((r 1).1 i) (v 1) = 0 := by
    intro i
    have hi := congrFun hvMap i
    simpa [twoLinearSyzygyProductMap, Fin.sum_univ_two] using hi
  have hvzero : v = 0 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 = 0 := by
        by_contra hv1
        have hr1zero : (r 1).1 = 0 := by
          funext i
          apply formMulRight_injective hv1
          have hi := hvrel i
          rw [hv0, formMul_zero_right, zero_add] at hi
          simpa using hi
        have hr1Subtype : r 1 = 0 := by
          apply Subtype.ext
          exact hr1zero
        exact LinearIndependent.ne_zero 1 hr hr1Subtype
      funext i
      fin_cases i
      · exact hv0
      · exact hv1
    · by_cases hvLI : LinearIndependent ℝ (![v 0, v 1] : Fin 2 → Form 1)
      · let pair : Fin 2 → Form 1 := ![v 0, v 1]
        have hmem : ∀ i : Fin 3,
            ![(r 0).1 i, (r 1).1 i] ∈
              LinearMap.ker (linearPairProductMap pair) := by
          intro i
          rw [LinearMap.mem_ker]
          change formMul (pair 0) ((r 0).1 i) +
            formMul (pair 1) ((r 1).1 i) = 0
          have hi := hvrel i
          apply Subtype.ext
          have hival := congrArg Subtype.val hi
          simpa [pair, formMul, add_comm, mul_comm, mul_left_comm,
            mul_assoc] using hival
        have hspan : ∀ i : Fin 3,
            ![(r 0).1 i, (r 1).1 i] ∈
              ℝ ∙ linearPairKoszul pair := by
          intro i
          apply linearPairProductMap_ker_le_koszulLine
            hvLI
          exact hmem i
        choose c hc using fun i : Fin 3 ↦
          Submodule.mem_span_singleton.mp (hspan i)
        let d : Fin 3 → ℝ := fun i ↦ -c i
        have hr1factor : ∀ i : Fin 3,
            (r 1).1 i = d i • v 0 := by
          intro i
          have hi := congrFun (hc i) 1
          have hi' : (r 1).1 i = -(c i • v 0) := by
            simpa [pair, linearPairKoszul] using hi.symm
          dsimp only [d]
          calc
            (r 1).1 i = -(c i • v 0) := hi'
            _ = (-c i) • v 0 := (neg_smul (c i) (v 0)).symm
        have hr1syz : indexedFormMulMap (b := 1) u (r 1).1 = 0 :=
          LinearMap.mem_ker.mp (r 1).2
        have hcombMul : formMul (∑ i : Fin 3, d i • u i) (v 0) = 0 := by
          apply Subtype.ext
          rw [indexedFormMulMap_apply, Fin.sum_univ_three] at hr1syz
          have hval := congrArg Subtype.val hr1syz
          simp only [formMul, Submodule.coe_add, Submodule.coe_zero] at hval
          rw [hr1factor 0, hr1factor 1, hr1factor 2] at hval
          simp only [formMul_val, Fin.sum_univ_three, Submodule.coe_add,
            Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
            Submodule.coe_zero]
          simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul] at hval
          linear_combination hval
        have hcomb : ∑ i : Fin 3, d i • u i = 0 := by
          apply formMulRight_injective hv0
          change formMul (∑ i : Fin 3, d i • u i) (v 0) =
            formMul 0 (v 0)
          simp only [formMul_zero_left]
          exact hcombMul
        have hdZero := Fintype.linearIndependent_iff.mp hu d hcomb
        have hr1zero : (r 1).1 = 0 := by
          funext i
          calc
            (r 1).1 i = d i • v 0 := hr1factor i
            _ = 0 := by rw [hdZero i, zero_smul]
        have hr1Subtype : r 1 = 0 := by
          apply Subtype.ext
          exact hr1zero
        exact (LinearIndependent.ne_zero 1 hr hr1Subtype).elim
      · obtain ⟨c, hv1⟩ :=
          exists_smul_eq_of_pair_not_linearIndependent hv0 hvLI
        have hrow : (r 0).1 + c • (r 1).1 = 0 := by
          funext i
          have hi := hvrel i
          rw [hv1, formMul_smul_right] at hi
          apply formMulRight_injective hv0
          change formMul ((r 0).1 i + c • (r 1).1 i) (v 0) =
            formMul 0 (v 0)
          apply Subtype.ext
          simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
            MvPolynomial.smul_eq_C_mul, Submodule.coe_zero]
          have hival := congrArg Subtype.val hi
          simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
            MvPolynomial.smul_eq_C_mul, Submodule.coe_zero] at hival
          linear_combination hival
        let coeff : Fin 2 → ℝ := ![1, c]
        have hrel : ∑ j : Fin 2, coeff j • r j = 0 := by
          rw [Fin.sum_univ_two]
          apply Subtype.ext
          simpa [coeff] using hrow
        have hcoeff : ∀ j : Fin 2, coeff j = 0 :=
          (Fintype.linearIndependent_iff (R := ℝ) (v := r)).mp
            hr coeff hrel
        have : (1 : ℝ) = 0 := by simpa [coeff] using hcoeff 0
        norm_num at this
  apply sub_eq_zero.mp
  change s - t = 0
  exact hvzero

/-- The range of the two-row product map is a six-dimensional subspace of
the quadratic syzygy kernel. -/
theorem six_le_finrank_quadraticSyzygyKernel_of_two_linearSyzygies
    {u : Fin 3 → Form 2} (hu : LinearIndependent ℝ u)
    {r : Fin 2 → LinearMap.ker (indexedFormMulMap (b := 1) u)}
    (hr : LinearIndependent ℝ r) :
    6 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) := by
  let M := twoLinearSyzygyProductMap u r
  have hMker : LinearMap.range M ≤
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
    rintro _ ⟨s, rfl⟩
    exact twoLinearSyzygyProductMap_mem_quadraticKernel u r s
  calc
    6 = Module.finrank ℝ (Fin 2 → Form 1) := by
      rw [Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    _ = Module.finrank ℝ (LinearMap.range M) := by
      symm
      exact LinearMap.finrank_range_of_inj
        (twoLinearSyzygyProductMap_injective hu hr)
    _ ≤ Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 2) u)) :=
      Submodule.finrank_mono hMker

/-- Three independent quadrics whose linear shadow has dimension at most
seven have quadratic shadow of dimension at most twelve. -/
theorem finrank_threeQuadrics_quadraticShadow_le_twelve_of_linearShadow_le_seven
    (U : Submodule ℝ (Form 2))
    (hU : Module.finrank ℝ U = 3)
    (hshadow : Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) ≤ 7) :
    Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 2))) ≤ 12 := by
  obtain ⟨ub, hub⟩ :=
    exists_linearIndependent_of_le_finrank (show 3 ≤ Module.finrank ℝ U by
      omega)
  let u : Fin 3 → Form 2 := fun i ↦ (ub i).1
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcU : ∑ j : Fin 3, c j • ub j = 0 := by
      apply Subtype.ext
      simpa [u] using hc
    exact (Fintype.linearIndependent_iff (R := ℝ) (v := ub)).mp
      hub c hcU i
  let T₁ := indexedFormMulMap (b := 1) u
  have hT₁range : LinearMap.range T₁ =
      submoduleProduct U (⊤ : Submodule ℝ (Form 1)) := by
    change LinearMap.range (indexedFormMulMap (b := 1) u) = _
    have hspan : Submodule.span ℝ (Set.range u) = U := by
      apply Submodule.eq_of_le_of_finrank_eq
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (ub i).2
      · rw [finrank_span_eq_card hu]
        exact hU.symm
    rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker T₁) := by
    have hrankNullity := T₁.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 3 → Form 1) = 9 := by
      rw [Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    rw [hdomain, hT₁range] at hrankNullity
    omega
  obtain ⟨r, hr⟩ :=
    exists_linearIndependent_of_le_finrank
      (show 2 ≤ Module.finrank ℝ (LinearMap.ker T₁) by omega)
  have hquadKer : 6 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) :=
    six_le_finrank_quadraticSyzygyKernel_of_two_linearSyzygies hu hr
  have hrankNullity :=
    (indexedFormMulMap (b := 2) u).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 3 → Form 2) = 18 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain] at hrankNullity
  have hrange : Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 2) u)) ≤ 12 := by
    omega
  have hspan : Submodule.span ℝ (Set.range u) = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (ub i).2
    · rw [finrank_span_eq_card hu]
      exact hU.symm
  rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  change Module.finrank ℝ
      ((Submodule.pi Set.univ (fun _ : Fin 3 ↦
        (⊤ : Submodule ℝ (Form 2)))).map
          (indexedFormMulMap (b := 2) u)) ≤ 12
  rw [Submodule.pi_top, Submodule.map_top]
  exact hrange

/-- Equality-form wrapper for the standard seven-dimensional endpoint. -/
theorem finrank_threeQuadrics_quadraticShadow_le_twelve_of_linearShadow_seven
    (U : Submodule ℝ (Form 2))
    (hU : Module.finrank ℝ U = 3)
    (hshadow : Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) = 7) :
    Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 2))) ≤ 12 :=
  finrank_threeQuadrics_quadraticShadow_le_twelve_of_linearShadow_le_seven
    U hU hshadow.le

/-- Quadrics obtained by multiplying every linear form by a fixed line. -/
def fixedLinearQuadraticBlock (n : Form 1) : Submodule ℝ (Form 2) :=
  LinearMap.range (formMulLeft (b := 1) n)

theorem finrank_fixedLinearQuadraticBlock
    {n : Form 1} (hn : n ≠ 0) :
    Module.finrank ℝ (fixedLinearQuadraticBlock n) = 3 := by
  rw [fixedLinearQuadraticBlock, LinearMap.finrank_range_of_inj,
    finrank_form_one]
  exact formMulLeft_injective hn

/-- A three-dimensional quadratic space with at most six cubic multiples is
the full space of multiples of one nonzero line.  This is the generic
Hilbert--Burch converse used in the minimal-shadow branch. -/
theorem exists_linearFactorQuadrics_eq_of_threeQuadrics_linearShadow_le_six
    (U : Submodule ℝ (Form 2))
    (hU : Module.finrank ℝ U = 3)
    (hshadow : Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) ≤ 6) :
    ∃ n : Form 1, n ≠ 0 ∧ U = fixedLinearQuadraticBlock n := by
  obtain ⟨ub, hub⟩ :=
    exists_linearIndependent_of_le_finrank (show 3 ≤ Module.finrank ℝ U by
      omega)
  let u : Fin 3 → Form 2 := fun i ↦ (ub i).1
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcU : ∑ j : Fin 3, c j • ub j = 0 := by
      apply Subtype.ext
      simpa [u] using hc
    exact (Fintype.linearIndependent_iff (R := ℝ) (v := ub)).mp
      hub c hcU i
  have hspan : Submodule.span ℝ (Set.range u) = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (ub i).2
    · rw [finrank_span_eq_card hu]
      exact hU.symm
  by_contra hnone
  push Not at hnone
  have hnoCommon : ¬ QuadraticTripleHasCommonLinearFactor u := by
    rintro ⟨n, hn, a, hq⟩
    apply hnone n hn
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨a i, ?_⟩
      exact (hq i).symm
    · rw [hU, finrank_fixedLinearQuadraticBlock hn]
  have hprimitive : IsPrimitiveVector
      (fun i ↦ homogenizeForm (u i)) :=
    homogenizedQuadraticTriple_isPrimitive hu hnoCommon
  let T := quadricLinearRelationMap u
  have hker : Module.finrank ℝ (LinearMap.ker T) ≤ 2 := by
    by_contra hnot
    have hthree : 3 ≤ Module.finrank ℝ (LinearMap.ker T) := by omega
    obtain ⟨sK, hsK⟩ := exists_linearIndependent_of_le_finrank hthree
    let s : Fin 3 → (Fin 3 → Form 1) := fun j ↦ (sK j).1
    have hsLI : LinearIndependent ℝ s := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcK : ∑ j : Fin 3, c j • sK j = 0 := by
        apply Subtype.ext
        simpa [s] using hc
      exact (Fintype.linearIndependent_iff (R := ℝ) (v := sK)).mp
        hsK c hcK i
    let emb : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
    let rows : Fin 2 → (Fin 3 → Form 1) := fun j ↦ s (emb j)
    have hrowsLI : LinearIndependent ℝ rows :=
      hsLI.comp emb emb.injective
    have hrowsRel : ∀ j : Fin 2,
        quadricLinearRelationMap u (rows j) = 0 := by
      intro j
      exact (sK (emb j)).2
    have hcross : koszulCross3
        (fun i ↦ homogenizeForm (rows 0 i))
        (fun i ↦ homogenizeForm (rows 1 i)) ≠ 0 :=
      homogenized_syzygy_cross_ne_zero_of_independent_relations
        hu hrowsLI hrowsRel
    have hthirdRel : quadricLinearRelationMap u (s 2) = 0 :=
      (sK 2).2
    have hthirdSpan : s 2 ∈ Submodule.span ℝ (Set.range rows) :=
      taggedLinearSyzygy_mem_span_of_primitive hu hrowsRel hcross
        hprimitive hthirdRel
    have hthirdNotSpan :=
      (linearIndependent_iff_notMem_span.mp hsLI) (2 : Fin 3)
    apply hthirdNotSpan
    refine (Submodule.span_mono ?_) hthirdSpan
    rintro _ ⟨j, rfl⟩
    refine ⟨emb j, ?_, rfl⟩
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]
    intro heq
    have hval := congrArg Fin.val heq
    simp [emb] at hval
    omega
  have hrangeLower : 7 ≤ Module.finrank ℝ (LinearMap.range T) := by
    have hrankNullity := T.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 3 → Form 1) = 9 := by
      rw [Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    rw [hdomain] at hrankNullity
    omega
  have hTrange : LinearMap.range T =
      submoduleProduct U (⊤ : Submodule ℝ (Form 1)) := by
    have hT : T = indexedFormMulMap (b := 1) u := by rfl
    rw [hT, ← hspan,
      ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  rw [hTrange] at hrangeLower
  have : 7 ≤ 6 := hrangeLower.trans hshadow
  omega

/-! ## The common-line alternative

When the three quadrics have the minimal six-dimensional shadow, their
cubic shadow is a full common-line block.  After adjoining the sole extra
cubic which occurs in the `t = 2`, `d = 10` colon, multiplication by linear
forms still has dimension at most twelve.  The count is simply
`10 + 3 - 1`: the two quartic blocks meet in the product of the displayed
line and cubic. -/

/-- Cubics obtained by multiplying every quadric by a fixed line. -/
def fixedLinearCubicBlock (n : Form 1) : Submodule ℝ (Form 3) :=
  LinearMap.range (formMulLeft (b := 2) n)

/-- The linear shadow of one fixed cubic. -/
def fixedCubicLinearShadowBlock (w : Form 3) : Submodule ℝ (Form 4) :=
  LinearMap.range (formMulLeft (b := 1) w)

/-- A full common-line cubic block plus one additional nonzero cubic has
linear shadow of dimension at most twelve. -/
theorem finrank_commonLineCubicBlock_sup_one_linearShadow_le_twelve
    (n : Form 1) (w : Form 3) (hn : n ≠ 0) (hw : w ≠ 0) :
    Module.finrank ℝ
      (submoduleProduct (fixedLinearCubicBlock n ⊔ ℝ ∙ w)
        (⊤ : Submodule ℝ (Form 1))) ≤ 12 := by
  let N₃ := fixedLinearCubicBlock n
  let N₄ : Submodule ℝ (Form 4) :=
    LinearMap.range (formMulLeft (b := 3) n)
  let W₄ := fixedCubicLinearShadowBlock w
  have hproduct : submoduleProduct (N₃ ⊔ ℝ ∙ w)
      (⊤ : Submodule ℝ (Form 1)) ≤ N₄ ⊔ W₄ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp z.1.2
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg
    have hN : formMul (formMul n a) (z.2 : Form 1) ∈ N₄ := by
      refine ⟨formMul a (z.2 : Form 1), ?_⟩
      apply Subtype.ext
      exact (formMul_assoc n a (z.2 : Form 1)).symm
    have hW : formMul g (z.2 : Form 1) ∈ W₄ := by
      rw [← hc, formMul_smul_left]
      refine ⟨c • (z.2 : Form 1), ?_⟩
      exact formMul_smul_right w c (z.2 : Form 1)
    change formMul (z.1 : Form 3) (z.2 : Form 1) ∈ N₄ ⊔ W₄
    rw [← hfg, formMul_add_left]
    exact Submodule.add_mem _
      ((show N₄ ≤ N₄ ⊔ W₄ from le_sup_left) hN)
      ((show W₄ ≤ N₄ ⊔ W₄ from le_sup_right) hW)
  have hN₄ : Module.finrank ℝ N₄ = 10 := by
    rw [show N₄ = LinearMap.range (formMulLeft (b := 3) n) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact finrank_form_three
    · exact formMulLeft_injective hn
  have hW₄ : Module.finrank ℝ W₄ = 3 := by
    rw [show W₄ = LinearMap.range (formMulLeft (b := 1) w) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact finrank_form_one
    · exact formMulLeft_injective hw
  let nw : Form 4 := formMul n w
  have hnw : nw ≠ 0 := by
    intro hzero
    have hnval : n.1 ≠ 0 := fun h ↦ hn (Subtype.ext h)
    have hwval : w.1 ≠ 0 := fun h ↦ hw (Subtype.ext h)
    have hval := congrArg Subtype.val hzero
    exact (mul_ne_zero hnval hwval) (by simpa [nw, formMul] using hval)
  have hline : ℝ ∙ nw ≤ N₄ ⊓ W₄ := by
    apply (Submodule.span_singleton_le_iff_mem nw _).mpr
    constructor
    · exact ⟨w, rfl⟩
    · refine ⟨n, ?_⟩
      apply Subtype.ext
      exact formMul_comm w n
  have hinf : 1 ≤ Module.finrank ℝ ↑(N₄ ⊓ W₄) := by
    calc
      1 = Module.finrank ℝ (ℝ ∙ nw) := by
        rw [finrank_span_singleton hnw]
      _ ≤ Module.finrank ℝ ↑(N₄ ⊓ W₄) :=
        Submodule.finrank_mono hline
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq N₄ W₄
  have hsup : Module.finrank ℝ ↑(N₄ ⊔ W₄) ≤ 12 := by
    rw [hN₄, hW₄] at hgrass
    omega
  exact (Submodule.finrank_mono hproduct).trans hsup

/-- The linear shadow of the full quadratic block `n*S₁` is exactly the
full cubic block `n*S₂`. -/
theorem fixedLinearQuadraticBlock_linearShadow_eq_fixedLinearCubicBlock
    (n : Form 1) :
    submoduleProduct (fixedLinearQuadraticBlock n)
        (⊤ : Submodule ℝ (Form 1)) =
      fixedLinearCubicBlock n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := z.1.2
    change formMul (z.1 : Form 2) (z.2 : Form 1) ∈
      fixedLinearCubicBlock n
    rw [← ha]
    refine ⟨formMul a (z.2 : Form 1), ?_⟩
    apply Subtype.ext
    exact (formMul_assoc n a (z.2 : Form 1)).symm
  · rintro _ ⟨q, rfl⟩
    have hq : q ∈ submoduleProduct
        (⊤ : Submodule ℝ (Form 1))
        (⊤ : Submodule ℝ (Form 1)) := by
      rw [submoduleProduct_top_linears_eq_top]
      exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun (q : Form 2) _hq ↦
        formMul n q ∈ submoduleProduct (fixedLinearQuadraticBlock n)
          (⊤ : Submodule ℝ (Form 1))) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨z, rfl⟩
      have hna : formMul n (z.1 : Form 1) ∈
          fixedLinearQuadraticBlock n := ⟨(z.1 : Form 1), rfl⟩
      have hmem := formMul_mem_submoduleProduct hna z.2.2
      have hassoc : formMul n
          (formMul (z.1 : Form 1) (z.2 : Form 1)) =
          formMul (formMul n (z.1 : Form 1)) (z.2 : Form 1) := by
        apply Subtype.ext
        exact (formMul_assoc n (z.1 : Form 1) (z.2 : Form 1)).symm
      rwa [hassoc]
    · simp
    · intro a b _ha _hb ha hb
      rw [formMul_add_right]
      exact Submodule.add_mem _ ha hb
    · intro c a _ha ha
      rw [formMul_smul_right]
      exact Submodule.smul_mem _ c ha

/-- Multiplying the linear shadow of quadrics once more is contained in
their quadratic shadow. -/
theorem quadraticLinearShadow_linearShadow_le_quadraticShadow
    (U : Submodule ℝ (Form 2)) :
    submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form 1)))
        (⊤ : Submodule ℝ (Form 1)) ≤
      submoduleProduct U (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  refine Submodule.span_induction
    (p := fun (f : Form 3) _hf ↦
      formMul f (z.2 : Form 1) ∈
        submoduleProduct U (⊤ : Submodule ℝ (Form 2)))
    ?_ ?_ ?_ ?_ z.1.2
  · rintro _ ⟨y, rfl⟩
    have hmem : formMul (y.1 : Form 2)
        (formMul (y.2 : Form 1) (z.2 : Form 1)) ∈
        submoduleProduct U (⊤ : Submodule ℝ (Form 2)) :=
      formMul_mem_submoduleProduct y.1.2 Submodule.mem_top
    have hassoc : formMul
          (formMul (y.1 : Form 2) (y.2 : Form 1)) (z.2 : Form 1) =
        formMul (y.1 : Form 2)
          (formMul (y.2 : Form 1) (z.2 : Form 1)) := by
      apply Subtype.ext
      exact formMul_assoc (y.1 : Form 2) (y.2 : Form 1) (z.2 : Form 1)
    rwa [hassoc]
  · simp
  · intro f g _hf _hg hf hg
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro c f _hf hf
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hf

/-- The complete two-case `C₃` persistence statement.  Any
seven-dimensional cubic space containing the linear shadow of three
independent quadrics has linear shadow at most twelve. -/
theorem finrank_sevenCubics_linearShadow_le_twelve_of_contains_threeQuadricsShadow
    (U : Submodule ℝ (Form 2)) (C₃ : Submodule ℝ (Form 3))
    (hU : Module.finrank ℝ U = 3)
    (hC₃ : Module.finrank ℝ C₃ = 7)
    (hcontain : submoduleProduct U (⊤ : Submodule ℝ (Form 1)) ≤ C₃) :
    Module.finrank ℝ
      (submoduleProduct C₃ (⊤ : Submodule ℝ (Form 1))) ≤ 12 := by
  let S := submoduleProduct U (⊤ : Submodule ℝ (Form 1))
  have hSle : Module.finrank ℝ S ≤ 7 := by
    rw [← hC₃]
    exact Submodule.finrank_mono hcontain
  by_cases hSseven : Module.finrank ℝ S = 7
  · have hSC : S = C₃ :=
      Submodule.eq_of_le_of_finrank_eq hcontain (by rw [hSseven, hC₃])
    rw [← hSC]
    calc
      Module.finrank ℝ
          (submoduleProduct S (⊤ : Submodule ℝ (Form 1))) ≤
          Module.finrank ℝ
            (submoduleProduct U (⊤ : Submodule ℝ (Form 2))) :=
        Submodule.finrank_mono
          (quadraticLinearShadow_linearShadow_le_quadraticShadow U)
      _ ≤ 12 :=
        finrank_threeQuadrics_quadraticShadow_le_twelve_of_linearShadow_le_seven
          U hU hSle
  · have hSsix : Module.finrank ℝ S ≤ 6 := by omega
    obtain ⟨n, hn, hUn⟩ :=
      exists_linearFactorQuadrics_eq_of_threeQuadrics_linearShadow_le_six
        U hU hSsix
    have hSN : S = fixedLinearCubicBlock n := by
      dsimp only [S]
      rw [hUn,
        fixedLinearQuadraticBlock_linearShadow_eq_fixedLinearCubicBlock]
    have hNdim : Module.finrank ℝ (fixedLinearCubicBlock n) = 6 := by
      rw [fixedLinearCubicBlock, LinearMap.finrank_range_of_inj,
        finrank_form_two]
      exact formMulLeft_injective hn
    have hSdim : Module.finrank ℝ S = 6 := by rw [hSN, hNdim]
    have hne : S ≠ C₃ := by
      intro heq
      have hdim := congrArg
        (fun V : Submodule ℝ (Form 3) ↦ Module.finrank ℝ V) heq
      change Module.finrank ℝ S = Module.finrank ℝ C₃ at hdim
      rw [hSdim, hC₃] at hdim
      omega
    have hlt : S < C₃ := lt_of_le_of_ne hcontain hne
    obtain ⟨w, hwC, hwS⟩ := SetLike.exists_of_lt hlt
    have hw : w ≠ 0 := by
      intro hzero
      apply hwS
      rw [hzero]
      exact S.zero_mem
    have hdis : Disjoint S (ℝ ∙ w) :=
      Submodule.disjoint_span_singleton_of_notMem hwS
    have hsupLe : S ⊔ ℝ ∙ w ≤ C₃ :=
      sup_le hcontain ((Submodule.span_singleton_le_iff_mem w C₃).mpr hwC)
    have hsupDim : Module.finrank ℝ ↑(S ⊔ (ℝ ∙ w)) = 7 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S
        (ℝ ∙ w : Submodule ℝ (Form 3))
      rw [hdis.eq_bot, finrank_bot, finrank_span_singleton hw,
        hSdim] at hgrass
      omega
    have hCeq : C₃ = S ⊔ ℝ ∙ w := by
      symm
      exact Submodule.eq_of_le_of_finrank_eq hsupLe
        (by rw [hsupDim, hC₃])
    rw [hCeq, hSN]
    exact finrank_commonLineCubicBlock_sup_one_linearShadow_le_twelve
      n w hn hw

/-! ## Normalized `t = 2`, `d = 10` decomposition

The preceding theorem controls the colon quartics.  The remaining
calculation is the direct complete-intersection decomposition: every
quadric is a sum of an `e`-multiple and a binary quadric, so the degree-five
product lies in `e C₄ + q B₃`. -/

/-- In a splitting `S₁ = ℝ e ⊕ W`, every quadric is the sum of an
`e`-multiple and a binary quadric on `W`. -/
theorem topQuadratics_le_fixedLine_sup_binaryQuadrics
    (e : Form 1) (W : Submodule ℝ (Form 1))
    (htop : ℝ ∙ e ⊔ W = ⊤) :
    (⊤ : Submodule ℝ (Form 2)) ≤
      submoduleProduct (ℝ ∙ e) (⊤ : Submodule ℝ (Form 1)) ⊔
        binaryQuadrics W := by
  rw [← submoduleProduct_top_linears_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  have haMem : (z.1 : Form 1) ∈ ℝ ∙ e ⊔ W := by
    rw [htop]
    exact Submodule.mem_top
  have hbMem : (z.2 : Form 1) ∈ ℝ ∙ e ⊔ W := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨ae, hae, aw, haw, ha⟩ := Submodule.mem_sup.mp haMem
  obtain ⟨be, hbe, bw, hbw, hb⟩ := Submodule.mem_sup.mp hbMem
  let E₂ := submoduleProduct (ℝ ∙ e)
    (⊤ : Submodule ℝ (Form 1))
  have hae_be : formMul ae be ∈ E₂ :=
    formMul_mem_submoduleProduct hae Submodule.mem_top
  have hae_bw : formMul ae bw ∈ E₂ :=
    formMul_mem_submoduleProduct hae Submodule.mem_top
  have haw_be : formMul aw be ∈ E₂ := by
    have h : formMul be aw ∈ E₂ :=
      formMul_mem_submoduleProduct hbe
        (show aw ∈ (⊤ : Submodule ℝ (Form 1)) from Submodule.mem_top)
    have hcomm : formMul aw be = formMul be aw := by
      apply Subtype.ext
      exact formMul_comm aw be
    rwa [hcomm]
  have haw_bw : formMul aw bw ∈ binaryQuadrics W :=
    formMul_mem_binaryQuadrics haw hbw
  have hexpand : formMul (z.1 : Form 1) (z.2 : Form 1) =
      (formMul ae be + formMul ae bw + formMul aw be) + formMul aw bw := by
    rw [← ha, ← hb, formMul_add_left, formMul_add_right,
      formMul_add_right]
    abel
  change formMul (z.1 : Form 1) (z.2 : Form 1) ∈
    E₂ ⊔ binaryQuadrics W
  rw [hexpand]
  exact Submodule.add_mem _
    ((show E₂ ≤ E₂ ⊔ binaryQuadrics W from le_sup_left)
      (Submodule.add_mem E₂
        (Submodule.add_mem E₂ hae_be hae_bw) haw_be))
    ((show binaryQuadrics W ≤ E₂ ⊔ binaryQuadrics W from le_sup_right)
      haw_bw)

/-- If `U*S₁` lies in `C₃`, then `U*S₂` lies in `C₃*S₁`. -/
theorem quadraticShadow_le_cubicLinearShadow_of_linearShadow_le
    (U : Submodule ℝ (Form 2)) (C₃ : Submodule ℝ (Form 3))
    (hcontain : submoduleProduct U (⊤ : Submodule ℝ (Form 1)) ≤ C₃) :
    submoduleProduct U (⊤ : Submodule ℝ (Form 2)) ≤
      submoduleProduct C₃ (⊤ : Submodule ℝ (Form 1)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  have hq : (z.2 : Form 2) ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 1))
      (⊤ : Submodule ℝ (Form 1)) := by
    rw [submoduleProduct_top_linears_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun (q : Form 2) _hq ↦
      formMul (z.1 : Form 2) q ∈
        submoduleProduct C₃ (⊤ : Submodule ℝ (Form 1)))
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨y, rfl⟩
    have hul : formMul (z.1 : Form 2) (y.1 : Form 1) ∈ C₃ :=
      hcontain (formMul_mem_submoduleProduct z.1.2 y.1.2)
    have hmem := formMul_mem_submoduleProduct hul y.2.2
    have hassoc : formMul (z.1 : Form 2)
          (formMul (y.1 : Form 1) (y.2 : Form 1)) =
        formMul (formMul (z.1 : Form 2) (y.1 : Form 1))
          (y.2 : Form 1) := by
      apply Subtype.ext
      exact (formMul_assoc (z.1 : Form 2) (y.1 : Form 1)
        (y.2 : Form 1)).symm
    rwa [hassoc]
  · simp
  · intro a b _ha _hb ha hb
    rw [formMul_add_right]
    exact Submodule.add_mem _ ha hb
  · intro c a _ha ha
    rw [formMul_smul_right]
    exact Submodule.smul_mem _ c ha

/-- A singleton-factor product is the range of multiplication restricted
to the second subspace. -/
theorem submoduleProduct_span_singleton_eq_restrictedRange
    {a b : ℕ} (f : Form a) (H : Submodule ℝ (Form b)) :
    submoduleProduct (ℝ ∙ f) H =
      LinearMap.range ((formMulLeft (b := b) f).domRestrict H) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.1.2
    refine ⟨c • z.2, ?_⟩
    change formMul f (c • (z.2 : Form b)) =
      formMul (z.1 : Form a) (z.2 : Form b)
    rw [formMul_smul_right, ← hc, formMul_smul_left]
  · rintro _ ⟨z, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f) z.2

/-- The contribution of `e*U` to degree five lies in `e*C₄` whenever
`U*S₂ ⊆ C₄`. -/
theorem linearQuadraticBlock_quadraticProduct_le_linearQuarticBlock
    (e : Form 1) (U : Submodule ℝ (Form 2))
    (C₄ : Submodule ℝ (Form 4))
    (hUC : submoduleProduct U (⊤ : Submodule ℝ (Form 2)) ≤ C₄) :
    submoduleProduct (submoduleProduct (ℝ ∙ e) U)
        (⊤ : Submodule ℝ (Form 2)) ≤
      submoduleProduct (ℝ ∙ e) C₄ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  refine Submodule.span_induction
    (p := fun (f : Form 3) _hf ↦
      formMul f (z.2 : Form 2) ∈ submoduleProduct (ℝ ∙ e) C₄)
    ?_ ?_ ?_ ?_ z.1.2
  · rintro _ ⟨y, rfl⟩
    have hus : formMul (y.2 : Form 2) (z.2 : Form 2) ∈ C₄ :=
      hUC (formMul_mem_submoduleProduct y.2.2 Submodule.mem_top)
    have hmem := formMul_mem_submoduleProduct y.1.2 hus
    have hassoc : formMul
          (formMul (y.1 : Form 1) (y.2 : Form 2)) (z.2 : Form 2) =
        formMul (y.1 : Form 1)
          (formMul (y.2 : Form 2) (z.2 : Form 2)) := by
      apply Subtype.ext
      exact formMul_assoc (y.1 : Form 1) (y.2 : Form 2) (z.2 : Form 2)
    rwa [hassoc]
  · simp
  · intro f g _hf _hg hf hg
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro c f _hf hf
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hf

/-- The contribution of `q*W` splits between `e*C₄` and the fixed
binary cubic block `q*B₃`. -/
theorem quadraticLinearBlock_quadraticProduct_le_linearQuartic_sup_binaryCubic
    (e : Form 1) (q : Form 2) (W : Submodule ℝ (Form 1))
    (C₃ : Submodule ℝ (Form 3)) (C₄ : Submodule ℝ (Form 4))
    (htop : ℝ ∙ e ⊔ W = ⊤)
    (hqW : (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) W :
      Submodule ℝ (Form 3)) ≤ C₃)
    (hC₄ : C₄ = submoduleProduct C₃ (⊤ : Submodule ℝ (Form 1))) :
    submoduleProduct
        (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) W :
          Submodule ℝ (Form 3))
        (⊤ : Submodule ℝ (Form 2)) ≤
      (submoduleProduct (ℝ ∙ e) C₄ : Submodule ℝ (Form 5)) ⊔
        (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2))
          (binaryCubics W) : Submodule ℝ (Form 5)) := by
  let E₅ : Submodule ℝ (Form 5) := submoduleProduct (ℝ ∙ e) C₄
  let Q₅ : Submodule ℝ (Form 5) :=
    submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) (binaryCubics W)
  have hquad := topQuadratics_le_fixedLine_sup_binaryQuadrics e W htop
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, rfl⟩
  refine Submodule.span_induction
    (p := fun (f : Form 3) _hf ↦ formMul f (z.2 : Form 2) ∈ E₅ ⊔ Q₅)
    ?_ ?_ ?_ ?_ z.1.2
  · rintro _ ⟨y, rfl⟩
    have hs : (z.2 : Form 2) ∈
        submoduleProduct (ℝ ∙ e) (⊤ : Submodule ℝ (Form 1)) ⊔
          binaryQuadrics W := hquad Submodule.mem_top
    obtain ⟨se, hse, sb, hsb, hsum⟩ := Submodule.mem_sup.mp hs
    have hleft : formMul
        (formMul (y.1 : Form 2) (y.2 : Form 1)) se ∈ E₅ := by
      refine Submodule.span_induction
        (p := fun (s : Form 2) _hs ↦
          formMul (formMul (y.1 : Form 2) (y.2 : Form 1)) s ∈ E₅)
        ?_ ?_ ?_ ?_ hse
      · rintro _ ⟨t, rfl⟩
        have hqw : formMul (y.1 : Form 2) (y.2 : Form 1) ∈ C₃ :=
          hqW (formMul_mem_submoduleProduct y.1.2 y.2.2)
        have hqwl : formMul
            (formMul (y.1 : Form 2) (y.2 : Form 1)) (t.2 : Form 1) ∈ C₄ := by
          rw [hC₄]
          exact formMul_mem_submoduleProduct hqw t.2.2
        have hmem := formMul_mem_submoduleProduct t.1.2 hqwl
        have hreorder : formMul
              (formMul (y.1 : Form 2) (y.2 : Form 1))
              (formMul (t.1 : Form 1) (t.2 : Form 1)) =
            formMul (t.1 : Form 1)
              (formMul (formMul (y.1 : Form 2) (y.2 : Form 1))
                (t.2 : Form 1)) := by
          apply Subtype.ext
          simp only [formMul]
          ring
        rwa [hreorder]
      · simp
      · intro a b _ha _hb ha hb
        rw [formMul_add_right]
        exact Submodule.add_mem _ ha hb
      · intro c a _ha ha
        rw [formMul_smul_right]
        exact Submodule.smul_mem _ c ha
    have hright : formMul
        (formMul (y.1 : Form 2) (y.2 : Form 1)) sb ∈ Q₅ := by
      have hwb : formMul (y.2 : Form 1) sb ∈ binaryCubics W :=
        formMul_mem_binaryCubics y.2.2 hsb
      have hmem := formMul_mem_submoduleProduct y.1.2 hwb
      have hassoc : formMul
            (formMul (y.1 : Form 2) (y.2 : Form 1)) sb =
          formMul (y.1 : Form 2) (formMul (y.2 : Form 1) sb) := by
        apply Subtype.ext
        exact formMul_assoc (y.1 : Form 2) (y.2 : Form 1) sb
      rwa [hassoc]
    change formMul (formMul (y.1 : Form 2) (y.2 : Form 1))
      (z.2 : Form 2) ∈ E₅ ⊔ Q₅
    rw [← hsum, formMul_add_right]
    exact Submodule.add_mem _
      ((show E₅ ≤ E₅ ⊔ Q₅ from le_sup_left) hleft)
      ((show Q₅ ≤ E₅ ⊔ Q₅ from le_sup_right) hright)
  · simp
  · intro f g _hf _hg hf hg
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro c f _hf hf
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hf

/-- The unconditional normalized `t = 2`, `d = 10` persistence theorem.
The cubic space has the CI presentation `L = eU + qW`; its colon cubics
form a seven-plane `C₃` containing both `U*S₁` and `qW`. -/
theorem finrank_normalized_tTwo_shadowTen_quadraticProduct_le_sixteen
    (L : Submodule ℝ (Form 3)) (U : Submodule ℝ (Form 2))
    (C₃ : Submodule ℝ (Form 3))
    (e : Form 1) (q : Form 2) (W : Submodule ℝ (Form 1))
    (he : e ≠ 0) (hq : q ≠ 0)
    (htop : ℝ ∙ e ⊔ W = ⊤)
    (hW : Module.finrank ℝ W = 2)
    (hU : Module.finrank ℝ U = 3)
    (hC₃ : Module.finrank ℝ C₃ = 7)
    (hUS : submoduleProduct U (⊤ : Submodule ℝ (Form 1)) ≤ C₃)
    (hqW : (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) W :
      Submodule ℝ (Form 3)) ≤ C₃)
    (hL : L = submoduleProduct (ℝ ∙ e) U ⊔
      (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) W :
        Submodule ℝ (Form 3))) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16 := by
  let C₄ := submoduleProduct C₃ (⊤ : Submodule ℝ (Form 1))
  let E₅ : Submodule ℝ (Form 5) := submoduleProduct (ℝ ∙ e) C₄
  let Q₅ : Submodule ℝ (Form 5) :=
    submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) (binaryCubics W)
  have hC₄ : Module.finrank ℝ C₄ ≤ 12 :=
    finrank_sevenCubics_linearShadow_le_twelve_of_contains_threeQuadricsShadow
      U C₃ hU hC₃ hUS
  have hUC : submoduleProduct U (⊤ : Submodule ℝ (Form 2)) ≤ C₄ := by
    exact quadraticShadow_le_cubicLinearShadow_of_linearShadow_le
      U C₃ hUS
  have hePart : submoduleProduct (submoduleProduct (ℝ ∙ e) U)
      (⊤ : Submodule ℝ (Form 2)) ≤ E₅ :=
    linearQuadraticBlock_quadraticProduct_le_linearQuarticBlock
      e U C₄ hUC
  have hqPart : submoduleProduct
      (submoduleProduct (ℝ ∙ q : Submodule ℝ (Form 2)) W :
        Submodule ℝ (Form 3))
      (⊤ : Submodule ℝ (Form 2)) ≤ E₅ ⊔ Q₅ := by
    exact quadraticLinearBlock_quadraticProduct_le_linearQuartic_sup_binaryCubic
      e q W C₃ C₄ htop hqW rfl
  have hA : submoduleProduct L (⊤ : Submodule ℝ (Form 2)) ≤
      E₅ ⊔ Q₅ := by
    rw [hL, submoduleProduct_sup_left]
    exact sup_le (hePart.trans le_sup_left) hqPart
  have hE : Module.finrank ℝ E₅ = Module.finrank ℝ C₄ := by
    rw [show E₅ = submoduleProduct (ℝ ∙ e) C₄ by rfl,
      submoduleProduct_span_singleton_eq_restrictedRange,
      LinearMap.finrank_range_of_inj]
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective he hxy
  have hQ : Module.finrank ℝ Q₅ = 4 := by
    rw [show Q₅ = submoduleProduct
        (ℝ ∙ q : Submodule ℝ (Form 2)) (binaryCubics W) by rfl,
      submoduleProduct_span_singleton_eq_restrictedRange,
      LinearMap.finrank_range_of_inj]
    · exact finrank_binaryCubics_eq_four_of_finrank_eq_two W hW
    · intro x y hxy
      apply Subtype.ext
      exact formMulLeft_injective hq hxy
  have hsup : Module.finrank ℝ ↑(E₅ ⊔ Q₅) ≤ 16 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E₅ Q₅
    rw [hE, hQ] at hgrass
    omega
  exact (Submodule.finrank_mono hA).trans hsup

end TernarySextic
