import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFive

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The five-pivot first-coordinate triangle with the `x³` pivot removed. -/

theorem cubicExponent_mem_firstVariableTriangleErase30_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentFirstVariableTriangleErase30 →
        e = cubicExponent10 ∨ e = cubicExponent11 ∨
          e = cubicExponent12 ∨ e = cubicExponent20 ∨
          e = cubicExponent21 := by
  native_decide

/-- In the `x³`-missing shape, the first overlap still identifies `q₁₁`
with the second-coordinate multiple of `q₁₀`. -/
theorem ReducedCubicShadowData.firstVariableErase30_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    formMul q11 homogenizingLinearForm =
      formMul q10 (variableLinearForm 1) := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq10 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent10 →
      q10.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 e he10 he hne.symm
  have hq11 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent11 →
      q11.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 e he11 he hne.symm
  have hq10_30 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent10 cubicExponent30 he10
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q11 homogenizingLinearForm -
    formMul q10 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hefirst
    rcases quarticExponent_firstVariable_cases e hefirst with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hq11 cubicExponent10 he10 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq10_10,
        boundedExponentFinsupp_quartic11, hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent11 he11 (by native_decide),
        boundedExponentFinsupp_quartic12,
        hq11 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hq11 cubicExponent20 he20 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent20 he20 (by native_decide),
        boundedExponentFinsupp_quartic21,
        hq11 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30, hq11_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq10_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- The second overlap in the `x³`-missing shape identifies `q₁₂` with
the next second-coordinate multiple. -/
theorem ReducedCubicShadowData.firstVariableErase30_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he12 : cubicExponent12 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q12 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
    formMul q12 homogenizingLinearForm =
      formMul q11 (variableLinearForm 1) := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq12_12 : q12.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 1 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_self cubicExponent12 he12
  have hq11 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent11 →
      q11.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 e he11 he hne.symm
  have hq12 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent12 →
      q12.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q12] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent12 e he12 he hne.symm
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq12_30 : q12.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent12 cubicExponent30 he12
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q12 homogenizingLinearForm -
    formMul q11 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent12 he12)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hefirst
    rcases quarticExponent_firstVariable_cases e hefirst with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hq12 cubicExponent10 he10 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hq11 cubicExponent10 he10 (by native_decide),
        boundedExponentFinsupp_quartic11,
        hq12 cubicExponent11 he11 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11,
        boundedExponentFinsupp_quartic12, hq12_12]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq11 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hq12 cubicExponent20 he20 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        hq11 cubicExponent20 he20 (by native_decide),
        boundedExponentFinsupp_quartic21,
        hq12 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq11 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30, hq12_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq11_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- The bottom row in the `x³`-missing shape is a tagged linear form. -/
theorem ReducedCubicShadowData.firstVariableErase30_q10_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    q10.1.totalDegree ≤ 1 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have h11 : formMul q11 homogenizingLinearForm =
      formMul q10 (variableLinearForm 1) := by
    simpa [q10, q11] using D.firstVariableErase30_q11_relation hshape hcard
  have h12 : formMul q12 homogenizingLinearForm =
      formMul q11 (variableLinearForm 1) := by
    simpa [q11, q12] using D.firstVariableErase30_q12_relation hshape hcard
  have hq10_03 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) h11
    change (formMul q11 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent04) =
      (formMul q10 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent04) at hcoeff
    rw [coeff_formMul_homogenizing,
      form_coeff_eq_zero_of_visibleDegree_gt q11 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q10 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    exact hcoeff.symm
  have hq11_03 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) h12
    change (formMul q12 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent04) =
      (formMul q11 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent04) at hcoeff
    rw [coeff_formMul_homogenizing,
      form_coeff_eq_zero_of_visibleDegree_gt q12 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    exact hcoeff.symm
  have hq10_02 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent03)) h11
    change (formMul q11 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent03) =
      (formMul q10 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent03) at hcoeff
    rw [coeff_formMul_variable_at_bounded q10 quarticExponent03
        cubicExponent02 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_homogenizing, boundedExponentFinsupp_quartic03, hq11_03]
      at hcoeff
    exact hcoeff.symm
  have hq10Other : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent10 →
      q10.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 e he10 he hne.symm
  have hq10_30 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent10 cubicExponent30 he10
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  apply cubic_totalDegree_le_one_of_high_coeff_zero q10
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
    · exact hq10_02
    · exact hq10_03
    · exact hq10Other cubicExponent11 he11 (by native_decide)
    · exact hq10Other cubicExponent12 he12 (by native_decide)
    · exact hq10Other cubicExponent20 he20 (by native_decide)
    · exact hq10Other cubicExponent21 he21 (by native_decide)
    · exact hq10_30
  · exact form_coeff_eq_zero_of_visibleDegree_gt q10 s (by omega)

/-- The upper mixed row remains the second-coordinate multiple of `q₂₀`. -/
theorem ReducedCubicShadowData.firstVariableErase30_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he21 : cubicExponent21 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let q21 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
    formMul q21 homogenizingLinearForm =
      formMul q20 (variableLinearForm 1) := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq21_21 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 1 := by
    simpa [q21] using D.coeff_basisIndexOfExponent_self cubicExponent21 he21
  have hq20 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent20 →
      q20.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 e he20 he hne.symm
  have hq21 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent21 →
      q21.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q21] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent21 e he21 he hne.symm
  have hq20_30 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent20 cubicExponent30 he20
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq21_30 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q21] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent21 cubicExponent30 he21
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q21 homogenizingLinearForm -
    formMul q20 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent21 he21)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
  have hFcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hefirst
    rcases quarticExponent_firstVariable_cases e hefirst with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hq21 cubicExponent10 he10 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        hq20 cubicExponent10 he10 (by native_decide),
        boundedExponentFinsupp_quartic11,
        hq21 cubicExponent11 he11 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hq20 cubicExponent11 he11 (by native_decide),
        boundedExponentFinsupp_quartic12,
        hq21 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq20 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hq21 cubicExponent20 he20 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq20_20,
        boundedExponentFinsupp_quartic21, hq21_21]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq20 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30, hq21_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq20_30]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- Row reduction determines `q₂₀` modulo the two factored bottom rows. -/
theorem ReducedCubicShadowData.firstVariableErase30_q20_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
    let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
    formMul q20 homogenizingLinearForm -
        formMul q10 (variableLinearForm 0) +
        a • formMul q10 homogenizingLinearForm +
        b • formMul q11 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle := by
    rw [hshape]
    exact Finset.erase_subset _ _
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
  have hq10deg : q10.1.totalDegree ≤ 1 := by
    simpa [q10] using
      D.firstVariableErase30_q10_totalDegree_le_one hshape hcard
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq10 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent10 →
      q10.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 e he10 he hne.symm
  have hq11 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent11 →
      q11.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 e he11 he hne.symm
  have hq20 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent20 →
      q20.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 e he20 he hne.symm
  have hq10_02 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 0 := by
    apply form_coeff_eq_zero_of_totalDegree_lt q10
    rw [boundedExponentFinsupp_sum]
    norm_num [cubicExponent02]
    omega
  have hq10_03 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 0 := by
    apply form_coeff_eq_zero_of_totalDegree_lt q10
    rw [boundedExponentFinsupp_sum]
    norm_num [cubicExponent03]
    omega
  have hq10_30 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent10 cubicExponent30 he10
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq20_30 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent20 cubicExponent30 he20
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q20 homogenizingLinearForm -
      formMul q10 (variableLinearForm 0) +
      a • formMul q10 homogenizingLinearForm +
      b • formMul q11 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.sub_mem
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp)
      · exact Submodule.smul_mem _ a (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp))
    · exact Submodule.smul_mem _ b (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hefirst
    rcases quarticExponent_firstVariable_cases e hefirst with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic10,
        hq20 cubicExponent10 he10 (by native_decide), hq10_10,
        hq11 cubicExponent10 he10 (by native_decide)]
      simp [a]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hq20 cubicExponent11 he11 (by native_decide),
        hq10 cubicExponent11 he11 (by native_decide), hq11_11]
      simp [b]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq10_02,
        boundedExponentFinsupp_quartic12,
        hq20 cubicExponent12 he12 (by native_decide),
        hq10 cubicExponent12 he12 (by native_decide),
        hq11 cubicExponent12 he12 (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide), hq10_03,
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq10_10,
        boundedExponentFinsupp_quartic20, hq20_20,
        hq10 cubicExponent20 he20 (by native_decide),
        hq11 cubicExponent20 he20 (by native_decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hq20 cubicExponent21 he21 (by native_decide),
        hq10 cubicExponent11 he11 (by native_decide),
        hq10 cubicExponent21 he21 (by native_decide),
        hq11 cubicExponent21 he21 (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent12 he12 (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent20 he20 (by native_decide),
        boundedExponentFinsupp_quartic30, hq20_30, hq10_30, hq11_30]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent21 he21 (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide), hq10_30,
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
  exact D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- The five reduced rows in the `x³`-missing equality shape share one
nonzero tagged linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_firstVariableErase30
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase30)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq10deg : q10.1.totalDegree ≤ 1 := by
    simpa [q10] using
      D.firstVariableErase30_q10_totalDegree_le_one hshape hcard
  let ell : Form 1 := ⟨q10.1, hq10deg⟩
  let z : Form 1 := homogenizingLinearForm
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let z2 : Form 2 := formMul z z
  let yz : Form 2 := formMul y z
  let y2 : Form 2 := formMul y y
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
  let p20 : Form 1 := x - a • z - b • y
  let p20z : Form 2 := formMul p20 z
  let p20y : Form 2 := formMul p20 y
  have h11 : formMul q11 z = formMul q10 y := by
    simpa [q10, q11, z, y] using
      D.firstVariableErase30_q11_relation hshape hcard
  have h12 : formMul q12 z = formMul q11 y := by
    simpa [q11, q12, z, y] using
      D.firstVariableErase30_q12_relation hshape hcard
  have h20zero : formMul q20 z - formMul q10 x +
      a • formMul q10 z + b • formMul q11 z = 0 := by
    simpa [q10, q11, q20, z, x, a, b] using
      D.firstVariableErase30_q20_relation hshape hcard
  have h20 : formMul q20 z = formMul q10 x -
      a • formMul q10 z - b • formMul q11 z := by
    apply sub_eq_zero.mp
    calc
      formMul q20 z - (formMul q10 x -
          a • formMul q10 z - b • formMul q11 z) =
          formMul q20 z - formMul q10 x +
            a • formMul q10 z + b • formMul q11 z := by abel
      _ = 0 := h20zero
  have h21 : formMul q21 z = formMul q20 y := by
    simpa [q20, q21, z, y] using
      D.firstVariableErase30_q21_relation hshape hcard
  have hf10 : q10 = formMul ell z2 := by
    apply Subtype.ext
    simp [ell, z2, z, formMul, homogenizingLinearForm]
  have hf11 : q11 = formMul ell yz := by
    have hv := congrArg Subtype.val h11
    apply Subtype.ext
    simpa [ell, yz, z, y, formMul, homogenizingLinearForm] using hv
  have hf12 : q12 = formMul ell y2 := by
    have hv12 := congrArg Subtype.val h12
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, yz, y2, z, y, formMul, homogenizingLinearForm]
      at hv12 hv11 ⊢
    rw [hv12, hv11]
    ring
  have hf20 : q20 = formMul ell p20z := by
    have hv20 := congrArg Subtype.val h20
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, p20z, p20, yz, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv20 hv11 ⊢
    rw [hv11] at hv20
    rw [hv20]
    ring
  have hf21 : q21 = formMul ell p20y := by
    have hv21 := congrArg Subtype.val h21
    have hv20 := congrArg Subtype.val hf20
    apply Subtype.ext
    simp [ell, p20y, p20z, p20, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv21 hv20 ⊢
    rw [hv21, hv20]
    ring
  have hell : ell ≠ 0 := by
    intro hz
    have hzval := congrArg Subtype.val hz
    have hq10zero : q10.1 = 0 := by
      simpa [ell] using hzval
    have hq10coeff :
        q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 := by
      simpa [q10] using
        D.coeff_basisIndexOfExponent_self cubicExponent10 he10
    have hzcoeff := congrArg
      (fun p ↦ p.coeff (boundedExponentFinsupp cubicExponent10)) hq10zero
    change q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 0
      at hzcoeff
    rw [hq10coeff] at hzcoeff
    norm_num at hzcoeff
  apply D.hasCommonLinearFactor_of_basis ell hell
  intro i
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heShape : e ∈ cubicExponentFirstVariableTriangleErase30 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_firstVariableTriangleErase30_cases e heShape with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf10⟩
  · exact ⟨yz, hf11⟩
  · exact ⟨y2, hf12⟩
  · exact ⟨p20z, hf20⟩
  · exact ⟨p20y, hf21⟩

end TernarySextic
