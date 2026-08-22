import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The second-coordinate equality triangle with the `y³` pivot removed. -/

theorem cubicExponent_mem_secondVariableTriangleErase03_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentSecondVariableTriangleErase03 →
        e = cubicExponent01 ∨ e = cubicExponent02 ∨
          e = cubicExponent11 ∨ e = cubicExponent12 ∨
          e = cubicExponent21 := by
  native_decide

theorem quarticExponent_mem_shadow_secondVariableTriangleErase03_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentSecondVariableTriangleErase03 →
        e = quarticExponent01 ∨ e = quarticExponent02 ∨
          e = quarticExponent03 ∨ e = quarticExponent11 ∨
          e = quarticExponent12 ∨ e = quarticExponent13 ∨
          e = quarticExponent21 ∨ e = quarticExponent22 ∨
          e = quarticExponent31 := by
  native_decide

/-- On a minimal product space, its exact finite monomial shadow is a set
of injective coefficient coordinates. -/
theorem ReducedCubicShadowData.eq_zero_of_shadowErase03_bounded_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  have hbounded :
      boundedExponentFinsupp (formLeadingExponent f hf) =
        MonomialOrder.lex.degree f.1 := by
    ext i
    rw [boundedExponentFinsupp_apply]
    exact formLeadingExponent_val f hf i
  have hleadzero := hcoeff (formLeadingExponent f hf) hleadmem
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff : f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  apply hleadCoeff
  rw [← hbounded]
  exact hleadzero

/-- Vanishing coefficients of a reduced basis element in the `y³`-less
second-coordinate triangle: other pivots, and lex-larger exponents. -/
theorem ReducedCubicShadowData.secondVariableErase03_coeff_eq_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (q : Form 3) (e0 e : CubicExponent) (he0 : e0 ∈ D.exponentSet)
    (hq : q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3))
    (h : (e ∈ cubicExponentSecondVariableTriangleErase03 ∧ e ≠ e0) ∨
      (e0.1 0).val < (e.1 0).val ∨
      ((e0.1 0).val = (e.1 0).val ∧ (e0.1 1).val < (e.1 1).val)) :
    q.1.coeff (boundedExponentFinsupp e) = 0 := by
  subst hq
  rcases h with ⟨hmem, hne⟩ | hlt | ⟨heq, hlt⟩
  · exact D.coeff_basisIndexOfExponent_of_ne e0 e he0
      (by rw [hshape]; exact hmem) hne.symm
  · exact D.coeff_basisIndexOfExponent_of_lt e0 e he0
      (boundedExponentFinsupp_lex_lt_of_first _ _ hlt)
  · exact D.coeff_basisIndexOfExponent_of_lt e0 e he0
      (boundedExponentFinsupp_lex_lt_of_second _ _ heq hlt)

/-- The bottom row is a tagged linear form. -/
theorem ReducedCubicShadowData.secondVariableErase03_q01_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    q01.1.totalDegree ≤ 1 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  apply cubic_totalDegree_le_one_of_high_coeff_zero q01
  intro s hs
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 3
  · generalize htDef : boundedExponentPairOfFinsupp 3 s hsLe = t
    have htFinsupp : boundedExponentFinsupp t = s := by
      rw [← htDef]
      exact boundedExponentFinsupp_ofFinsupp 3 s hsLe
    have htDegree : 2 ≤ (t.1 0).val + (t.1 1).val := by
      rw [← htFinsupp, boundedExponentFinsupp_sum] at hs
      exact hs
    rw [← htFinsupp]
    rcases cubicExponent_degree_at_least_two_cases t htDegree with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply D.coeff_basisIndexOfExponent_of_lt cubicExponent01 _ he01
      first
      | exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
      | exact boundedExponentFinsupp_lex_lt_of_second _ _
          (by decide) (by decide)
  · exact form_coeff_eq_zero_of_visibleDegree_gt q01 s (by omega)

/-- `z·q₀₂ = (y - e z)·q₀₁` where `e` is the constant tail of `q₀₁`. -/
theorem ReducedCubicShadowData.secondVariableErase03_q02_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    formMul q02 homogenizingLinearForm -
        formMul q01 (variableLinearForm 1) +
        (q01.1.coeff (boundedExponentFinsupp cubicExponent00)) •
          formMul q01 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  have hz := D.secondVariableErase03_coeff_eq_zero hshape
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  let F : Form 4 := formMul q02 homogenizingLinearForm -
      formMul q01 (variableLinearForm 1) +
      (q01.1.coeff (boundedExponentFinsupp cubicExponent00)) •
        formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp)
    · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic01,
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hq01_01]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02, hq02_02, hq01_01,
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic03,
        hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent10 he01 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent20 he01 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent30 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- The `y³` tail of the mixed row `q₁₁` vanishes: otherwise `y·q₁₁` would
produce a `y⁴` leading monomial outside the nine-element shadow. -/
theorem ReducedCubicShadowData.secondVariableErase03_q11_coeff03_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hz := D.secondVariableErase03_coeff_eq_zero hshape
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  let F : Form 4 := formMul q11 (variableLinearForm 1) -
      formMul q02 (variableLinearForm 0) -
      (q11.1.coeff (boundedExponentFinsupp cubicExponent10)) •
        formMul q11 homogenizingLinearForm +
      (q11.1.coeff (boundedExponentFinsupp cubicExponent10) *
        q11.1.coeff (boundedExponentFinsupp cubicExponent03)) •
        formMul q02 (variableLinearForm 1) -
      (q11.1.coeff (boundedExponentFinsupp cubicExponent00) +
        q11.1.coeff (boundedExponentFinsupp cubicExponent10) *
          q11.1.coeff (boundedExponentFinsupp cubicExponent03) *
          q02.1.coeff (boundedExponentFinsupp cubicExponent00)) •
        formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.add_mem
      · apply Submodule.sub_mem
        · apply Submodule.sub_mem
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
              (by simp)
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2
              (by simp)
        · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
            (by simp))
      · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2
          (by simp))
    · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rw [hshape] at he
    rcases quarticExponent_mem_shadow_secondVariableTriangleErase03_cases
      e he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic01,
        hz q11 cubicExponent11 cubicExponent01 he11 rfl (by native_decide),
        hq01_01]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hz q11 cubicExponent11 cubicExponent01 he11 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent02 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hz q11 cubicExponent11 cubicExponent02 he11 rfl (by native_decide),
        hq02_02,
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11, hq11_11,
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent10 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12, hq11_11, hq02_02,
        hz q11 cubicExponent11 cubicExponent12 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hz q11 cubicExponent11 cubicExponent12 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hz q11 cubicExponent11 cubicExponent20 he11 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent21 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent20 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hz q11 cubicExponent11 cubicExponent21 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hz q11 cubicExponent11 cubicExponent30 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent30 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
  have hF : F = 0 :=
    D.eq_zero_of_shadowErase03_bounded_coeff_zero hcard hFP hFcoeff
  have h04 := congrArg
    (fun f : Form 4 ↦ f.1.coeff (boundedExponentFinsupp quarticExponent04)) hF
  simp only [F, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, Submodule.coe_zero, MvPolynomial.coeff_add,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, MvPolynomial.coeff_zero,
    coeff_formMul_homogenizing] at h04
  rw [form_coeff_eq_zero_of_visibleDegree_gt q11
      (boundedExponentFinsupp quarticExponent04)
      (by rw [boundedExponentFinsupp_sum]; decide),
    form_coeff_eq_zero_of_visibleDegree_gt q01
      (boundedExponentFinsupp quarticExponent04)
      (by rw [boundedExponentFinsupp_sum]; decide),
    coeff_formMul_variable_at_bounded q11 quarticExponent04
      cubicExponent03 1 (by intro i; fin_cases i <;> decide),
    coeff_formMul_variable_at_bounded q02 quarticExponent04
      cubicExponent03 1 (by intro i; fin_cases i <;> decide),
    coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
      (by rw [boundedExponentFinsupp_apply]; decide),
    hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide)]
    at h04
  simp only [smul_eq_mul] at h04
  linear_combination h04

/-- The mixed row is the first-coordinate multiple of the bottom row. -/
theorem ReducedCubicShadowData.secondVariableErase03_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    formMul q11 homogenizingLinearForm =
      formMul q01 (variableLinearForm 0) := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hz := D.secondVariableErase03_coeff_eq_zero hshape
  have hc2 : q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
    simpa [q11] using D.secondVariableErase03_q11_coeff03_zero hshape hcard
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  let F : Form 4 := formMul q11 homogenizingLinearForm -
    formMul q01 (variableLinearForm 0)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic01,
        hz q11 cubicExponent11 cubicExponent01 he11 rfl (by native_decide)]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hz q11 cubicExponent11 cubicExponent02 he11 rfl (by native_decide)]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03, hc2]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq01_01,
        boundedExponentFinsupp_quartic11, hq11_11]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent12 he11 rfl (by native_decide)]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      ring
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent21 he11 rfl (by native_decide)]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      ring
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- `z·q₁₂ = (x + b y)·q₀₂ - b d z·q₀₁` with `b` the `y³` tail of `q₁₂`
and `d` the constant tail of `q₀₂`. -/
theorem ReducedCubicShadowData.secondVariableErase03_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he12 : cubicExponent12 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q12 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
    formMul q12 homogenizingLinearForm -
        formMul q02 (variableLinearForm 0) -
        (q12.1.coeff (boundedExponentFinsupp cubicExponent03)) •
          formMul q02 (variableLinearForm 1) +
        (q12.1.coeff (boundedExponentFinsupp cubicExponent03) *
          q02.1.coeff (boundedExponentFinsupp cubicExponent00)) •
          formMul q01 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have hz := D.secondVariableErase03_coeff_eq_zero hshape
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq12_12 : q12.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 1 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_self cubicExponent12 he12
  let F : Form 4 := formMul q12 homogenizingLinearForm -
      formMul q02 (variableLinearForm 0) -
      (q12.1.coeff (boundedExponentFinsupp cubicExponent03)) •
        formMul q02 (variableLinearForm 1) +
      (q12.1.coeff (boundedExponentFinsupp cubicExponent03) *
        q02.1.coeff (boundedExponentFinsupp cubicExponent00)) •
        formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · apply Submodule.sub_mem
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent12 he12)).2
            (by simp)
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2
            (by simp)
      · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2
          (by simp))
    · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic01,
        hz q12 cubicExponent12 cubicExponent01 he12 rfl (by native_decide),
        hq01_01]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        hz q12 cubicExponent12 cubicExponent02 he12 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic03, hq02_02,
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hz q12 cubicExponent12 cubicExponent11 he12 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent10 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12, hq12_12, hq02_02,
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hz q12 cubicExponent12 cubicExponent21 he12 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent20 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent30 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- `z·q₂₁ = x·q₁₁ + a y·q₀₂ - a d z·q₀₁` with `a` the `y³` tail of `q₂₁`
and `d` the constant tail of `q₀₂`. -/
theorem ReducedCubicShadowData.secondVariableErase03_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he21 : cubicExponent21 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q21 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
    formMul q21 homogenizingLinearForm -
        formMul q11 (variableLinearForm 0) -
        (q21.1.coeff (boundedExponentFinsupp cubicExponent03)) •
          formMul q02 (variableLinearForm 1) +
        (q21.1.coeff (boundedExponentFinsupp cubicExponent03) *
          q02.1.coeff (boundedExponentFinsupp cubicExponent00)) •
          formMul q01 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hz := D.secondVariableErase03_coeff_eq_zero hshape
  have hc2 : q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
    simpa [q11] using D.secondVariableErase03_q11_coeff03_zero hshape hcard
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq21_21 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 1 := by
    simpa [q21] using D.coeff_basisIndexOfExponent_self cubicExponent21 he21
  let F : Form 4 := formMul q21 homogenizingLinearForm -
      formMul q11 (variableLinearForm 0) -
      (q21.1.coeff (boundedExponentFinsupp cubicExponent03)) •
        formMul q02 (variableLinearForm 1) +
      (q21.1.coeff (boundedExponentFinsupp cubicExponent03) *
        q02.1.coeff (boundedExponentFinsupp cubicExponent00)) •
        formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · apply Submodule.sub_mem
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent21 he21)).2
            (by simp)
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
            (by simp)
      · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2
          (by simp))
    · exact Submodule.smul_mem _ _ (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic01,
        hz q21 cubicExponent21 cubicExponent01 he21 rfl (by native_decide),
        hq01_01]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        hz q21 cubicExponent21 cubicExponent02 he21 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent01 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent02 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic03, hq02_02,
        hz q01 cubicExponent01 cubicExponent03 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent04)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hz q02 cubicExponent02 cubicExponent03 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hz q21 cubicExponent21 cubicExponent11 he21 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent01 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent10 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent11 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hz q21 cubicExponent21 cubicExponent12 he21 rfl (by native_decide),
        hz q11 cubicExponent11 cubicExponent02 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent11 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent12 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent13)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hc2,
        hz q02 cubicExponent02 cubicExponent12 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21, hq21_21, hq11_11,
        hz q02 cubicExponent02 cubicExponent20 he02 rfl (by native_decide),
        hz q01 cubicExponent01 cubicExponent21 he01 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent22)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hz q11 cubicExponent11 cubicExponent12 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent21 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01
          (boundedExponentFinsupp quarticExponent31)
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hz q11 cubicExponent11 cubicExponent21 he11 rfl (by native_decide),
        hz q02 cubicExponent02 cubicExponent30 he02 rfl (by native_decide)]
      simp only [smul_eq_mul]
      ring
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- Deleting the `y³` pivot from the second-coordinate minimal triangle
still leaves a five-dimensional cubic subspace with a common linear factor
(the tagged bottom row `y + e z`). -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_secondVariableErase03
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase03)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq01deg : q01.1.totalDegree ≤ 1 := by
    simpa [q01] using D.secondVariableErase03_q01_totalDegree_le_one hshape
  let ell : Form 1 := ⟨q01.1, hq01deg⟩
  let z : Form 1 := homogenizingLinearForm
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let e : ℝ := q01.1.coeff (boundedExponentFinsupp cubicExponent00)
  let d : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q12.1.coeff (boundedExponentFinsupp cubicExponent03)
  let a : ℝ := q21.1.coeff (boundedExponentFinsupp cubicExponent03)
  let z2 : Form 2 := formMul z z
  let p02 : Form 1 := y - e • z
  let h02 : Form 2 := formMul p02 z
  let h11 : Form 2 := formMul x z
  let h12 : Form 2 := formMul (x + b • y) p02 - (b * d) • z2
  let h21 : Form 2 := formMul x x + a • formMul y p02 - (a * d) • z2
  have hA := D.secondVariableErase03_q02_relation hshape hcard
  have hB := D.secondVariableErase03_q11_relation hshape hcard
  have hC := D.secondVariableErase03_q12_relation hshape hcard
  have hD := D.secondVariableErase03_q21_relation hshape hcard
  dsimp only at hA hB hC hD
  have hvA := congrArg Subtype.val hA
  have hvB := congrArg Subtype.val hB
  have hvC := congrArg Subtype.val hC
  have hvD := congrArg Subtype.val hD
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_zero, formMul_val, homogenizingLinearForm,
    variableLinearForm, MvPolynomial.smul_eq_C_mul, mul_one,
    MvPolynomial.C_mul] at hvA hvB hvC hvD
  have hf01 : q01 = formMul ell z2 := by
    apply Subtype.ext
    simp [ell, z2, z, formMul, homogenizingLinearForm]
  have hf02 : q02 = formMul ell h02 := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul,
      formMul_val, ell, h02, p02, z, y, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul, mul_one, e]
    linear_combination hvA
  have hf11 : q11 = formMul ell h11 := by
    apply Subtype.ext
    simp only [formMul_val, ell, h11, x, z, homogenizingLinearForm,
      variableLinearForm, mul_one]
    linear_combination hvB
  have hf12 : q12 = formMul ell h12 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      formMul_val, ell, h12, z2, p02, x, y, z, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul, mul_one, e, b, d,
      MvPolynomial.C_mul, q01, q02, q12]
    linear_combination hvC +
      (MvPolynomial.X 0 + MvPolynomial.C
        (((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 :
          Form 3).1.coeff (boundedExponentFinsupp cubicExponent03)) *
          MvPolynomial.X 1) * hvA
  have hf21 : q21 = formMul ell h21 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      formMul_val, ell, h21, z2, p02, x, y, z, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul, mul_one, e, a, d,
      MvPolynomial.C_mul, q01, q02, q21]
    linear_combination hvD + MvPolynomial.X 0 * hvB +
      MvPolynomial.C
        (((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 :
          Form 3).1.coeff (boundedExponentFinsupp cubicExponent03)) *
          MvPolynomial.X 1 * hvA
  have hell : ell ≠ 0 := by
    intro hz
    have hzval := congrArg Subtype.val hz
    have hq01zero : q01.1 = 0 := by
      simpa [ell] using hzval
    have hq01coeff :
        q01.1.coeff (boundedExponentFinsupp cubicExponent01) = 1 := by
      simpa [q01] using
        D.coeff_basisIndexOfExponent_self cubicExponent01 he01
    have hzcoeff := congrArg
      (fun p ↦ p.coeff (boundedExponentFinsupp cubicExponent01)) hq01zero
    change q01.1.coeff (boundedExponentFinsupp cubicExponent01) = 0
      at hzcoeff
    rw [hq01coeff] at hzcoeff
    norm_num at hzcoeff
  apply D.hasCommonLinearFactor_of_basis ell hell
  intro i
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e'
  have he : e' ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heTriangle : e' ∈ cubicExponentSecondVariableTriangleErase03 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e' he = i :=
    D.basisIndexOfExponent_eq_of_total e' he i heDef
  rcases cubicExponent_mem_secondVariableTriangleErase03_cases e' heTriangle
    with rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf01⟩
  · exact ⟨h02, hf02⟩
  · exact ⟨h11, hf11⟩
  · exact ⟨h12, hf12⟩
  · exact ⟨h21, hf21⟩

end TernarySextic
