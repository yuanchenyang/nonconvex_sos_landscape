import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveFirst30

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The second-coordinate equality triangle with the `x²y` pivot removed. -/

theorem cubicExponent_mem_secondVariableTriangleErase21_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentSecondVariableTriangleErase21 →
        e = cubicExponent01 ∨ e = cubicExponent02 ∨
          e = cubicExponent03 ∨ e = cubicExponent11 ∨
          e = cubicExponent12 := by
  native_decide

/-- The bottom row remains a tagged linear form when the largest pivot is
removed. -/
theorem ReducedCubicShadowData.secondVariableErase21_q01_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21) :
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

/-- The pure-second-coordinate quadratic row obeys the same corrected
overlap relation after deleting the largest pivot. -/
theorem ReducedCubicShadowData.secondVariableErase21_q02_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21)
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
    let a : ℝ := q01.1.coeff (boundedExponentFinsupp cubicExponent00)
    formMul q02 homogenizingLinearForm -
        formMul q01 (variableLinearForm 1) +
        a • formMul q01 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let a : ℝ := q01.1.coeff (boundedExponentFinsupp cubicExponent00)
  have hq01deg : q01.1.totalDegree ≤ 1 := by
    simpa [q01] using D.secondVariableErase21_q01_totalDegree_le_one hshape
  have hq01high : ∀ t : CubicExponent,
      2 ≤ (t.1 0).val + (t.1 1).val →
      q01.1.coeff (boundedExponentFinsupp t) = 0 := by
    intro t ht
    apply form_coeff_eq_zero_of_totalDegree_lt q01
    rw [boundedExponentFinsupp_sum]
    omega
  have hq01_10 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 0 := by
    apply D.coeff_basisIndexOfExponent_of_lt cubicExponent01
      cubicExponent10 he01
    exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
  have hq01_21 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    apply D.coeff_basisIndexOfExponent_of_lt cubicExponent01
      cubicExponent21 he01
    exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
  have hq02_21 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    apply D.coeff_basisIndexOfExponent_of_lt cubicExponent02
      cubicExponent21 he02
    exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  let F : Form 4 := formMul q02 homogenizingLinearForm -
      formMul q01 (variableLinearForm 1) +
      a • formMul q01 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp)
    · exact Submodule.smul_mem _ a (formMul_mem_submoduleProduct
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
        hzero q02 cubicExponent02 cubicExponent01 he02 he01 rfl
          (by native_decide), hq01_01]
      simp [a]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq01_01,
        boundedExponentFinsupp_quartic02, hq02_02,
        hzero q01 cubicExponent01 cubicExponent02 he01 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        hzero q01 cubicExponent01 cubicExponent02 he01 he02 rfl
          (by native_decide), boundedExponentFinsupp_quartic03,
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent03 he01 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent03 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq01_10,
        boundedExponentFinsupp_quartic11,
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent11 he01 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent11 (by decide),
        boundedExponentFinsupp_quartic12,
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide),
        hzero q01 cubicExponent01 cubicExponent12 he01 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent12 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent20 (by decide),
        boundedExponentFinsupp_quartic21, hq02_21, hq01_21]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent21 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent30 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- The mixed row remains the first-coordinate multiple of the bottom row. -/
theorem ReducedCubicShadowData.secondVariableErase21_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21)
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
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq01_21 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent01 cubicExponent21 he01
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_21 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent21 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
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
        hzero q11 cubicExponent11 cubicExponent01 he11 he01 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq01_01,
        boundedExponentFinsupp_quartic11, hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        hzero q01 cubicExponent01 cubicExponent02 he01 he02 rfl
          (by native_decide), boundedExponentFinsupp_quartic12,
        hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hzero q01 cubicExponent01 cubicExponent03 he01 he03 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        hzero q01 cubicExponent01 cubicExponent11 he01 he11 rfl
          (by native_decide), boundedExponentFinsupp_quartic21, hq11_21]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q01 cubicExponent01 cubicExponent12 he01 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide), hq01_21]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- The upper mixed row is the first-coordinate multiple of `q₀₂`. -/
theorem ReducedCubicShadowData.secondVariableErase21_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21)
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
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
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
  have hq02_21 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent21 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq12_21 : q12.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent12 cubicExponent21 he12
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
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
          (by native_decide), boundedExponentFinsupp_quartic21, hq12_21]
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
          cubicExponent21 0 (by intro i; fin_cases i <;> decide), hq02_21]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- The last pure-second-coordinate row is obtained from `q₀₂` by one
more second-coordinate multiplication, after removing its constant tail. -/
theorem ReducedCubicShadowData.secondVariableErase21_q03_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21)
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
  have hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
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
  have hq01_21 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent01 cubicExponent21 he01
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq02_21 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent21 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq03_21 : q03.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q03] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent03 cubicExponent21 he03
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
        boundedExponentFinsupp_quartic21, hq03_21, hq01_21]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide), hq02_21,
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
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- Deleting the `x²y` pivot from the second-coordinate minimal triangle
still leaves a five-dimensional cubic subspace with a common linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_secondVariableErase21
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase21)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q03 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have hq01deg : q01.1.totalDegree ≤ 1 := by
    simpa [q01] using D.secondVariableErase21_q01_totalDegree_le_one hshape
  let ell : Form 1 := ⟨q01.1, hq01deg⟩
  let z : Form 1 := homogenizingLinearForm
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let z2 : Form 2 := formMul z z
  let a : ℝ := q01.1.coeff (boundedExponentFinsupp cubicExponent00)
  let p02 : Form 1 := y - a • z
  let p02z : Form 2 := formMul p02 z
  let c : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent00)
  let p03 : Form 2 := formMul p02 y - c • z2
  let xz : Form 2 := formMul x z
  let p02x : Form 2 := formMul p02 x
  have h02zero : formMul q02 z - formMul q01 y +
      a • formMul q01 z = 0 := by
    simpa [q01, q02, z, y, a] using
      D.secondVariableErase21_q02_relation hshape hcard
  have h02 : formMul q02 z = formMul q01 y -
      a • formMul q01 z := by
    apply sub_eq_zero.mp
    calc
      formMul q02 z - (formMul q01 y - a • formMul q01 z) =
          formMul q02 z - formMul q01 y +
            a • formMul q01 z := by abel
      _ = 0 := h02zero
  have h03zero : formMul q03 z - formMul q02 y +
      c • formMul q01 z = 0 := by
    simpa [q01, q02, q03, z, y, c] using
      D.secondVariableErase21_q03_relation hshape hcard
  have h03 : formMul q03 z = formMul q02 y -
      c • formMul q01 z := by
    apply sub_eq_zero.mp
    calc
      formMul q03 z - (formMul q02 y - c • formMul q01 z) =
          formMul q03 z - formMul q02 y +
            c • formMul q01 z := by abel
      _ = 0 := h03zero
  have h11 : formMul q11 z = formMul q01 x := by
    simpa [q01, q11, z, x] using
      D.secondVariableErase21_q11_relation hshape hcard
  have h12 : formMul q12 z = formMul q02 x := by
    simpa [q02, q12, z, x] using
      D.secondVariableErase21_q12_relation hshape hcard
  have hf01 : q01 = formMul ell z2 := by
    apply Subtype.ext
    simp [ell, z2, z, formMul, homogenizingLinearForm]
  have hf02 : q02 = formMul ell p02z := by
    have hv02 := congrArg Subtype.val h02
    apply Subtype.ext
    simp [ell, p02z, p02, z, y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv02 ⊢
    rw [hv02]
    ring
  have hf03 : q03 = formMul ell p03 := by
    have hv03 := congrArg Subtype.val h03
    have hv02 := congrArg Subtype.val hf02
    apply Subtype.ext
    simp [ell, p03, p02z, p02, z2, z, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv03 hv02 ⊢
    rw [hv02] at hv03
    rw [hv03]
    ring
  have hf11 : q11 = formMul ell xz := by
    have hv11 := congrArg Subtype.val h11
    apply Subtype.ext
    simpa [ell, xz, z, x, formMul, homogenizingLinearForm,
      variableLinearForm] using hv11
  have hf12 : q12 = formMul ell p02x := by
    have hv12 := congrArg Subtype.val h12
    have hv02 := congrArg Subtype.val hf02
    apply Subtype.ext
    simp [ell, p02x, p02z, p02, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv12 hv02 ⊢
    rw [hv12, hv02]
    ring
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
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heTriangle : e ∈ cubicExponentSecondVariableTriangleErase21 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_secondVariableTriangleErase21_cases e heTriangle with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf01⟩
  · exact ⟨p02z, hf02⟩
  · exact ⟨p03, hf03⟩
  · exact ⟨xz, hf11⟩
  · exact ⟨p02x, hf12⟩

end TernarySextic
