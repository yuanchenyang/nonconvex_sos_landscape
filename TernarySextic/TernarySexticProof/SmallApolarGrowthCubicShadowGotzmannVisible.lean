import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowCommonFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Coefficient recurrences in the two visible-coordinate minimal
cubic-shadow equality cases. -/

def quarticExponent01 : QuarticExponent := ⟨![0, 1], by decide⟩
def quarticExponent02 : QuarticExponent := ⟨![0, 2], by decide⟩
def quarticExponent03 : QuarticExponent := ⟨![0, 3], by decide⟩
def quarticExponent10 : QuarticExponent := ⟨![1, 0], by decide⟩
def quarticExponent11 : QuarticExponent := ⟨![1, 1], by decide⟩
def quarticExponent12 : QuarticExponent := ⟨![1, 2], by decide⟩
def quarticExponent20 : QuarticExponent := ⟨![2, 0], by decide⟩
def quarticExponent21 : QuarticExponent := ⟨![2, 1], by decide⟩
def quarticExponent22 : QuarticExponent := ⟨![2, 2], by decide⟩
def quarticExponent30 : QuarticExponent := ⟨![3, 0], by decide⟩
def quarticExponent31 : QuarticExponent := ⟨![3, 1], by decide⟩
def quarticExponent40 : QuarticExponent := ⟨![4, 0], by decide⟩

theorem boundedExponentFinsupp_eq_of_values
    {d e : ℕ} (a : BoundedExponentPair d) (b : BoundedExponentPair e)
    (h : ∀ i : Fin 2, (a.1 i).val = (b.1 i).val) :
    boundedExponentFinsupp a = boundedExponentFinsupp b := by
  apply Finsupp.ext
  intro i
  simpa only [boundedExponentFinsupp_apply] using h i

theorem boundedExponentFinsupp_quartic01 :
    boundedExponentFinsupp quarticExponent01 =
      boundedExponentFinsupp cubicExponent01 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic02 :
    boundedExponentFinsupp quarticExponent02 =
      boundedExponentFinsupp cubicExponent02 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic03 :
    boundedExponentFinsupp quarticExponent03 =
      boundedExponentFinsupp cubicExponent03 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic10 :
    boundedExponentFinsupp quarticExponent10 =
      boundedExponentFinsupp cubicExponent10 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic11 :
    boundedExponentFinsupp quarticExponent11 =
      boundedExponentFinsupp cubicExponent11 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic12 :
    boundedExponentFinsupp quarticExponent12 =
      boundedExponentFinsupp cubicExponent12 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic20 :
    boundedExponentFinsupp quarticExponent20 =
      boundedExponentFinsupp cubicExponent20 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic21 :
    boundedExponentFinsupp quarticExponent21 =
      boundedExponentFinsupp cubicExponent21 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem boundedExponentFinsupp_quartic30 :
    boundedExponentFinsupp quarticExponent30 =
      boundedExponentFinsupp cubicExponent30 := by
  apply boundedExponentFinsupp_eq_of_values
  intro i
  fin_cases i <;> decide

theorem quarticExponent_firstVariable_cases :
    ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      e = quarticExponent10 ∨ e = quarticExponent11 ∨
        e = quarticExponent12 ∨ e = quarticExponent13 ∨
        e = quarticExponent20 ∨ e = quarticExponent21 ∨
        e = quarticExponent22 ∨ e = quarticExponent30 ∨
        e = quarticExponent31 ∨ e = quarticExponent40 := by
  native_decide

theorem quarticExponent_secondVariable_cases :
    ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      e = quarticExponent01 ∨ e = quarticExponent02 ∨
        e = quarticExponent03 ∨ e = quarticExponent04 ∨
        e = quarticExponent11 ∨ e = quarticExponent12 ∨
        e = quarticExponent13 ∨ e = quarticExponent21 ∨
        e = quarticExponent22 ∨ e = quarticExponent31 := by
  native_decide

theorem cubicExponent_degree_at_least_two_cases :
    ∀ e : CubicExponent,
      2 ≤ (e.1 0).val + (e.1 1).val →
        e = cubicExponent02 ∨ e = cubicExponent03 ∨
          e = cubicExponent11 ∨ e = cubicExponent12 ∨
          e = cubicExponent20 ∨ e = cubicExponent21 ∨
          e = cubicExponent30 := by
  native_decide

theorem cubicExponent_mem_firstVariableTriangle_cases :
    ∀ e : CubicExponent, e ∈ cubicExponentFirstVariableTriangle →
      e = cubicExponent10 ∨ e = cubicExponent11 ∨
        e = cubicExponent12 ∨ e = cubicExponent20 ∨
        e = cubicExponent21 ∨ e = cubicExponent30 := by
  native_decide

theorem cubicExponent_mem_secondVariableTriangle_cases :
    ∀ e : CubicExponent, e ∈ cubicExponentSecondVariableTriangle →
      e = cubicExponent01 ∨ e = cubicExponent02 ∨
        e = cubicExponent03 ∨ e = cubicExponent11 ∨
        e = cubicExponent12 ∨ e = cubicExponent21 := by
  native_decide

theorem cubic_totalDegree_le_one_of_high_coeff_zero
    (f : Form 3)
    (hcoeff : ∀ s : Fin 2 →₀ ℕ,
      2 ≤ s.sum (fun _ n ↦ n) → f.1.coeff s = 0) :
    f.1.totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  have hleThree : s.sum (fun _ n ↦ n) ≤ 3 :=
    (MvPolynomial.le_totalDegree hs).trans f.2
  by_contra hnot
  have htwo : 2 ≤ s.sum (fun _ n ↦ n) := by omega
  exact (MvPolynomial.mem_support_iff.mp hs) (hcoeff s htwo)

theorem form_coeff_eq_zero_of_totalDegree_lt
    {d : ℕ} (f : Form d) (s : Fin 2 →₀ ℕ)
    (hs : f.1.totalDegree < s.sum (fun _ n ↦ n)) :
    f.1.coeff s = 0 := by
  apply MvPolynomial.notMem_support_iff.mp
  intro hmem
  exact (not_le_of_gt hs) (MvPolynomial.le_totalDegree hmem)

theorem ReducedCubicShadowData.coeff_firstVariable_basis
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
    (e : CubicExponent) (he : e ∈ D.exponentSet)
    (t : CubicExponent) (ht : (t.1 0).val ≠ 0) :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1.coeff
        (boundedExponentFinsupp t) = if e = t then 1 else 0 := by
  have htmem : t ∈ D.exponentSet := by
    rw [hshape]
    simp only [cubicExponentFirstVariableTriangle, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Nat.one_le_iff_ne_zero.mpr ht
  by_cases het : e = t
  · subst t
    simp only [ite_true]
    exact D.coeff_basisIndexOfExponent_self e he
  · simp only [het, ite_false]
    exact D.coeff_basisIndexOfExponent_of_ne e t he htmem het

theorem ReducedCubicShadowData.coeff_secondVariable_basis
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (e : CubicExponent) (he : e ∈ D.exponentSet)
    (t : CubicExponent) (ht : (t.1 1).val ≠ 0) :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1.coeff
        (boundedExponentFinsupp t) = if e = t then 1 else 0 := by
  have htmem : t ∈ D.exponentSet := by
    rw [hshape]
    simp only [cubicExponentSecondVariableTriangle, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Nat.one_le_iff_ne_zero.mpr ht
  by_cases het : e = t
  · subst t
    simp only [ite_true]
    exact D.coeff_basisIndexOfExponent_self e he
  · simp only [het, ite_false]
    exact D.coeff_basisIndexOfExponent_of_ne e t he htmem het

theorem ReducedCubicShadowData.eq_zero_of_firstVariable_bounded_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_firstVariable_coeff_zero hshape hcard hfP
  intro s hs
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 4
  · rw [← boundedExponentFinsupp_ofFinsupp 4 s hsLe]
    apply hcoeff
    simpa [boundedExponentPairOfFinsupp] using hs
  · exact form_coeff_eq_zero_of_visibleDegree_gt f s (by omega)

theorem ReducedCubicShadowData.eq_zero_of_secondVariable_bounded_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_secondVariable_coeff_zero hshape hcard hfP
  intro s hs
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 4
  · rw [← boundedExponentFinsupp_ofFinsupp 4 s hsLe]
    apply hcoeff
    simpa [boundedExponentPairOfFinsupp] using hs
  · exact form_coeff_eq_zero_of_visibleDegree_gt f s (by omega)

/-- In the first-visible-coordinate triangle, the first two reduced rows
are successive second-coordinate multiples. -/
theorem ReducedCubicShadowData.firstVariable_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hq10_10 : q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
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
        cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq10_10]
      rw [boundedExponentFinsupp_quartic11, hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
        cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent11 he11 (by native_decide)]
      rw [boundedExponentFinsupp_quartic12,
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
        hq10 cubicExponent20 he20 (by native_decide)]
      rw [boundedExponentFinsupp_quartic21,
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
        boundedExponentFinsupp_quartic30,
        hq11 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

/-- The next reduced row is the second-coordinate multiple of `q₁₁`. -/
theorem ReducedCubicShadowData.firstVariable_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq12_12 : q12.1.coeff (boundedExponentFinsupp cubicExponent12) = 1 := by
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
        hq11 cubicExponent10 he10 (by native_decide)]
      rw [boundedExponentFinsupp_quartic11,
        hq12 cubicExponent11 he11 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
        cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11]
      rw [boundedExponentFinsupp_quartic12, hq12_12]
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
        hq11 cubicExponent20 he20 (by native_decide)]
      rw [boundedExponentFinsupp_quartic21,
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
        boundedExponentFinsupp_quartic30,
        hq12 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq11 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

/-- The first reduced row in the first-coordinate triangle is in fact a
tagged linear form; the two possible higher pure-second-coordinate tails
are killed by the two successive overlap relations. -/
theorem ReducedCubicShadowData.firstVariable_q10_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  have h11 : formMul q11 homogenizingLinearForm =
      formMul q10 (variableLinearForm 1) := by
    simpa [q10, q11] using D.firstVariable_q11_relation hshape hcard
  have h12 : formMul q12 homogenizingLinearForm =
      formMul q11 (variableLinearForm 1) := by
    simpa [q11, q12] using D.firstVariable_q12_relation hshape hcard
  have hq10_03 :
      q10.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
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
  have hq11_03 :
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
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
  have hq10_02 :
      q10.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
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
    · exact hq10Other cubicExponent30 he30 (by native_decide)
  · exact form_coeff_eq_zero_of_visibleDegree_gt q10 s (by omega)

/-- Once `q₁₀` is linear, row reduction determines `q₂₀` modulo
the two already factored rows. -/
theorem ReducedCubicShadowData.firstVariable_q20_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by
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
  have hq10deg : q10.1.totalDegree ≤ 1 := by
    simpa [q10] using D.firstVariable_q10_totalDegree_le_one hshape hcard
  have hq10_10 : q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 := by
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
        hq20 cubicExponent10 he10 (by native_decide),
        hq10_10, hq11 cubicExponent10 he10 (by native_decide)]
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
        boundedExponentFinsupp_quartic30,
        hq20 cubicExponent30 he30 (by native_decide),
        hq10 cubicExponent20 he20 (by native_decide),
        hq10 cubicExponent30 he30 (by native_decide),
        hq11 cubicExponent30 he30 (by native_decide)]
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
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        hq10 cubicExponent30 he30 (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
  exact D.eq_zero_of_firstVariable_bounded_coeff_zero
    hshape hcard hFP hFcoeff

/-- The `q₂₁` row is the second-coordinate multiple of `q₂₀`. -/
theorem ReducedCubicShadowData.firstVariable_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq21_21 : q21.1.coeff (boundedExponentFinsupp cubicExponent21) = 1 := by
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
        boundedExponentFinsupp_quartic30,
        hq21 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq20 cubicExponent30 he30 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

/-- The last first-coordinate row is determined modulo the three already
factored rows by the pure-second-coordinate tail of `q₂₀`. -/
theorem ReducedCubicShadowData.firstVariable_q30_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he12 : cubicExponent12 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he30 : cubicExponent30 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q12 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let q30 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
    let c0 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
    let c1 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
    let c2 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
    formMul q30 homogenizingLinearForm -
        formMul q20 (variableLinearForm 0) +
        c0 • formMul q10 homogenizingLinearForm +
        c1 • formMul q11 homogenizingLinearForm +
        c2 • formMul q12 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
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
  let q30 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
  let c0 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
  let c1 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
  let c2 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
  have h21 : formMul q21 homogenizingLinearForm =
      formMul q20 (variableLinearForm 1) := by
    simpa [q20, q21] using D.firstVariable_q21_relation hshape hcard
  have hq20_03 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) h21
    change (formMul q21 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent04) =
      (formMul q20 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent04) at hcoeff
    rw [coeff_formMul_homogenizing,
      form_coeff_eq_zero_of_visibleDegree_gt q21 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    exact hcoeff.symm
  have hq10_10 : q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq12_12 : q12.1.coeff (boundedExponentFinsupp cubicExponent12) = 1 := by
    simpa [q12] using D.coeff_basisIndexOfExponent_self cubicExponent12 he12
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq30_30 : q30.1.coeff (boundedExponentFinsupp cubicExponent30) = 1 := by
    simpa [q30] using D.coeff_basisIndexOfExponent_self cubicExponent30 he30
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  let F : Form 4 := formMul q30 homogenizingLinearForm -
      formMul q20 (variableLinearForm 0) +
      c0 • formMul q10 homogenizingLinearForm +
      c1 • formMul q11 homogenizingLinearForm +
      c2 • formMul q12 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    repeat' apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent30 he30)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
    · exact Submodule.smul_mem _ c0 (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp))
    · exact Submodule.smul_mem _ c1 (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
    · exact Submodule.smul_mem _ c2 (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent12 he12)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e hefirst
    rcases quarticExponent_firstVariable_cases e hefirst with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic10,
        hzero q30 cubicExponent30 cubicExponent10 he30 he10 rfl
          (by native_decide),
        hq10_10,
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide),
        hzero q12 cubicExponent12 cubicExponent10 he12 he10 rfl
          (by native_decide)]
      simp [c0]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q30 cubicExponent30 cubicExponent11 he30 he11 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
          (by native_decide), hq11_11,
        hzero q12 cubicExponent12 cubicExponent11 he12 he11 rfl
          (by native_decide)]
      simp [c1]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hzero q30 cubicExponent30 cubicExponent12 he30 he12 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent12 he10 he12 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
          (by native_decide), hq12_12]
      simp [c2]
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide), hq20_03,
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic20,
        hzero q30 cubicExponent30 cubicExponent20 he30 he20 rfl
          (by native_decide),
        hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide),
        hzero q12 cubicExponent12 cubicExponent20 he12 he20 rfl
          (by native_decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hzero q30 cubicExponent30 cubicExponent21 he30 he21 rfl
          (by native_decide),
        hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent21 he10 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        hzero q12 cubicExponent12 cubicExponent21 he12 he21 rfl
          (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent12 he20 he12 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq20_20,
        boundedExponentFinsupp_quartic30, hq30_30,
        hzero q10 cubicExponent10 cubicExponent30 he10 he30 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide),
        hzero q12 cubicExponent12 cubicExponent30 he12 he30 rfl
          (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent21 he20 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent30 he20 he30 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
  exact D.eq_zero_of_firstVariable_bounded_coeff_zero
    hshape hcard hFP hFcoeff

/-- A six-dimensional first-coordinate minimal shadow has a genuine common
linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_firstVariable
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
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
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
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
  let q30 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
  have hq10deg : q10.1.totalDegree ≤ 1 := by
    simpa [q10] using D.firstVariable_q10_totalDegree_le_one hshape hcard
  let ell : Form 1 := ⟨q10.1, hq10deg⟩
  let z := homogenizingLinearForm
  let x := variableLinearForm 0
  let y := variableLinearForm 1
  let z2 : Form 2 := formMul z z
  let yz : Form 2 := formMul y z
  let y2 : Form 2 := formMul y y
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
  let p20 : Form 1 := x - a • z - b • y
  let p20z : Form 2 := formMul p20 z
  let p20y : Form 2 := formMul p20 y
  let c0 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
  let c1 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
  let c2 : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
  let p30 : Form 2 := formMul p20 x - c0 • z2 - c1 • yz - c2 • y2
  have h11 : formMul q11 z = formMul q10 y := by
    simpa [q10, q11, z, y] using D.firstVariable_q11_relation hshape hcard
  have h12 : formMul q12 z = formMul q11 y := by
    simpa [q11, q12, z, y] using D.firstVariable_q12_relation hshape hcard
  have h20zero : formMul q20 z - formMul q10 x +
      a • formMul q10 z + b • formMul q11 z = 0 := by
    simpa [q10, q11, q20, z, x, a, b] using
      D.firstVariable_q20_relation hshape hcard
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
    simpa [q20, q21, z, y] using D.firstVariable_q21_relation hshape hcard
  have h30zero : formMul q30 z - formMul q20 x +
      c0 • formMul q10 z + c1 • formMul q11 z +
      c2 • formMul q12 z = 0 := by
    simpa [q10, q11, q12, q20, q30, z, x, c0, c1, c2] using
      D.firstVariable_q30_relation hshape hcard
  have h30 : formMul q30 z = formMul q20 x -
      c0 • formMul q10 z - c1 • formMul q11 z -
      c2 • formMul q12 z := by
    apply sub_eq_zero.mp
    calc
      formMul q30 z - (formMul q20 x -
          c0 • formMul q10 z - c1 • formMul q11 z -
          c2 • formMul q12 z) =
          formMul q30 z - formMul q20 x +
            c0 • formMul q10 z + c1 • formMul q11 z +
            c2 • formMul q12 z := by abel
      _ = 0 := h30zero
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
    simp [ell, yz, y2, z, y, formMul, homogenizingLinearForm] at hv12 hv11 ⊢
    rw [hv12, hv11]
    ring
  have hf20 : q20 = formMul ell p20z := by
    have hv20 := congrArg Subtype.val h20
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, p20z, p20, yz, z, x, y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv20 hv11 ⊢
    rw [hv11] at hv20
    rw [hv20]
    ring
  have hf21 : q21 = formMul ell p20y := by
    have hv21 := congrArg Subtype.val h21
    have hv20 := congrArg Subtype.val hf20
    apply Subtype.ext
    simp [ell, p20y, p20z, p20, z, x, y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv21 hv20 ⊢
    rw [hv21, hv20]
    ring
  have hf30 : q30 = formMul ell p30 := by
    have hv30 := congrArg Subtype.val h30
    have hv20 := congrArg Subtype.val hf20
    have hv11 := congrArg Subtype.val hf11
    have hv12 := congrArg Subtype.val hf12
    apply Subtype.ext
    simp [ell, p30, p20z, p20, z2, yz, y2, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv30 hv20 hv11 hv12 ⊢
    rw [hv20, hv11, hv12] at hv30
    rw [hv30]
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
  have heTriangle : e ∈ cubicExponentFirstVariableTriangle := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_firstVariableTriangle_cases e heTriangle with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf10⟩
  · exact ⟨yz, hf11⟩
  · exact ⟨y2, hf12⟩
  · exact ⟨p20z, hf20⟩
  · exact ⟨p20y, hf21⟩
  · exact ⟨p30, hf30⟩

/-- In the second-visible-coordinate triangle, the mixed row is the
first-coordinate multiple of the first row. -/
theorem ReducedCubicShadowData.secondVariable_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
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
  have he01 : cubicExponent01 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he02 : cubicExponent02 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have hq01_01 : q01.1.coeff (boundedExponentFinsupp cubicExponent01) = 1 := by
    simpa [q01] using D.coeff_basisIndexOfExponent_self cubicExponent01 he01
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq01 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent01 →
      q01.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q01] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent01 e he01 he hne.symm
  have hq11 : ∀ e : CubicExponent, e ∈ D.exponentSet →
      e ≠ cubicExponent11 →
      q11.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he hne
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 e he11 he hne.symm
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
        hq11 cubicExponent01 he01 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hq11 cubicExponent02 he02 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hq11 cubicExponent03 he03 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
        cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq01_01]
      rw [boundedExponentFinsupp_quartic11, hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
        cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        hq01 cubicExponent02 he02 (by native_decide)]
      rw [boundedExponentFinsupp_quartic12,
        hq11 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hq01 cubicExponent03 he03 (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
        cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        hq01 cubicExponent11 he11 (by native_decide)]
      rw [boundedExponentFinsupp_quartic21,
        hq11 cubicExponent21 he21 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hq01 cubicExponent12 he12 (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hq01 cubicExponent21 he21 (by native_decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_secondVariable_bounded_coeff_zero
      hshape hcard hFP hFcoeff)

/-- The first row in the second-coordinate triangle has no terms of
visible degree greater than one. -/
theorem ReducedCubicShadowData.secondVariable_q01_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle) :
    let he01 : cubicExponent01 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q01 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
    q01.1.totalDegree ≤ 1 := by
  classical
  dsimp only
  have he01 : cubicExponent01 ∈ D.exponentSet := by
    rw [hshape]
    native_decide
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

/-- The pure-second-coordinate quadratic row is obtained from the common
linear row after eliminating its constant tail. -/
theorem ReducedCubicShadowData.secondVariable_q02_relation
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
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let a : ℝ := q01.1.coeff (boundedExponentFinsupp cubicExponent00)
  have hq01deg : q01.1.totalDegree ≤ 1 := by
    simpa [q01] using D.secondVariable_q01_totalDegree_le_one hshape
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
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent01 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent01 (by decide)]
      simp [a, show cubicExponent02 ≠ cubicExponent01 by native_decide]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent02 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent01 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent02 (by decide)]
      simp [show cubicExponent01 ≠ cubicExponent02 by native_decide]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic03,
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent03 (by decide),
        hq01high cubicExponent02 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent03 (by decide)]
      simp [show cubicExponent02 ≠ cubicExponent03 by native_decide,
        show cubicExponent01 ≠ cubicExponent03 by native_decide]
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent03 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq01_10,
        boundedExponentFinsupp_quartic11,
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent11 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent11 (by decide)]
      simp [show cubicExponent02 ≠ cubicExponent11 by native_decide,
        show cubicExponent01 ≠ cubicExponent11 by native_decide]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent12 (by decide),
        hq01high cubicExponent11 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent12 (by decide)]
      simp [show cubicExponent02 ≠ cubicExponent12 by native_decide,
        show cubicExponent01 ≠ cubicExponent12 by native_decide]
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent12 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        D.coeff_secondVariable_basis hshape cubicExponent02 he02
          cubicExponent21 (by decide),
        hq01high cubicExponent20 (by decide),
        D.coeff_secondVariable_basis hshape cubicExponent01 he01
          cubicExponent21 (by decide)]
      simp [show cubicExponent02 ≠ cubicExponent21 by native_decide,
        show cubicExponent01 ≠ cubicExponent21 by native_decide]
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent21 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hq01high cubicExponent30 (by decide),
        form_coeff_eq_zero_of_visibleDegree_gt q01 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      simp
  exact D.eq_zero_of_secondVariable_bounded_coeff_zero
    hshape hcard hFP hFcoeff

end TernarySextic
