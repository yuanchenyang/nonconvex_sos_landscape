import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannVisible

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Completion of the second-visible-coordinate minimal cubic-shadow case. -/

/-- The last pure-second-coordinate row is obtained from `q₀₂` by one
more second-coordinate multiplication, after removing its constant tail. -/
theorem ReducedCubicShadowData.secondVariable_q03_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he03 : cubicExponent03 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q03 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
    let c : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent00)
    formMul q03 homogenizingLinearForm -
        formMul q02 (variableLinearForm 1) +
        c • formMul q01 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q03 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
  let c : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent00)
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq03_03 : q03.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 1 := by
    simpa [q03] using D.coeff_basisIndexOfExponent_self cubicExponent03 he03
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq02_10 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent10 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_20 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent20 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_30 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent30 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q03 homogenizingLinearForm -
      formMul q02 (variableLinearForm 1) +
      c • formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent03 he03)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
    · exact Submodule.smul_mem _ c (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic01,
        hzero q03 cubicExponent03 cubicExponent01 he03 he01 rfl
          (by native_decide), hq01_01]
      simp [c]
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        hzero q03 cubicExponent03 cubicExponent02 he03 he02 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent01 he02 he01 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent02 he01 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq02_02,
        boundedExponentFinsupp_quartic03, hq03_03,
        hzero q01 cubicExponent01 cubicExponent03 he01 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq02_10,
        boundedExponentFinsupp_quartic11,
        hzero q03 cubicExponent03 cubicExponent11 he03 he11 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent11 he01 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hzero q03 cubicExponent03 cubicExponent12 he03 he12 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent12 he01 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq02_20,
        boundedExponentFinsupp_quartic21,
        hzero q03 cubicExponent03 cubicExponent21 he03 he21 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent21 he01 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq02_30,
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero
    hshape hcard hFP hFcoeff

/-- The mixed quadratic row is the first-coordinate multiple of `q₀₂`. -/
theorem ReducedCubicShadowData.secondVariable_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he12 : cubicExponent12 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q12 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
    formMul q12 homogenizingLinearForm =
      formMul q02 (variableLinearForm 0) := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq12_12 : q12.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 1 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_self cubicExponent12 he12
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  let F : Form 4 := formMul q12 homogenizingLinearForm -
    formMul q02 (variableLinearForm 0)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent12 he12)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic01,
        hzero q12 cubicExponent12 cubicExponent01 he12 he01 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hzero q12 cubicExponent12 cubicExponent02 he12 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hzero q12 cubicExponent12 cubicExponent03 he12 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent01 he02 he01 rfl
          (by native_decide), boundedExponentFinsupp_quartic11,
        hzero q12 cubicExponent12 cubicExponent11 he12 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq02_02,
        boundedExponentFinsupp_quartic12, hq12_12]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide), boundedExponentFinsupp_quartic21,
        hzero q12 cubicExponent12 cubicExponent21 he12 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

/-- The last mixed row is the first-coordinate multiple of `q₁₁`. -/
theorem ReducedCubicShadowData.secondVariable_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he21 : cubicExponent21 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q21 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
    formMul q21 homogenizingLinearForm =
      formMul q11 (variableLinearForm 0) := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq21_21 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 1 := by
    simpa [q21] using D.coeff_basisIndexOfExponent_self cubicExponent21 he21
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  let F : Form 4 := formMul q21 homogenizingLinearForm -
    formMul q11 (variableLinearForm 0)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent21 he21)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hesecond
    rcases quarticExponent_secondVariable_cases e hesecond with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic01,
        hzero q21 cubicExponent21 cubicExponent01 he21 he01 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hzero q21 cubicExponent21 cubicExponent02 he21 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hzero q21 cubicExponent21 cubicExponent03 he21 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent01 he11 he01 rfl
          (by native_decide), boundedExponentFinsupp_quartic11,
        hzero q21 cubicExponent21 cubicExponent11 he21 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide), boundedExponentFinsupp_quartic12,
        hzero q21 cubicExponent21 cubicExponent12 he21 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq11_11,
        boundedExponentFinsupp_quartic21, hq21_21]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

end TernarySextic
