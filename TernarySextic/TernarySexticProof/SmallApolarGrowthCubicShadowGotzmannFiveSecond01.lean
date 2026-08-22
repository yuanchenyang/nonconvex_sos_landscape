import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The second-coordinate equality triangle with the `yz²` pivot removed.

Every such five-dimensional subspace is `ℓ · H` with `ℓ = y + b z` and `H`
the quadrics vanishing at one point `[0 : c : 1]`. The factor `ℓ` is read off
the `xyz` row `q₁₁ = xy + b xz - c yz - bc z²`. -/

theorem cubicExponent_mem_secondVariableTriangleErase01_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentSecondVariableTriangleErase01 →
        e = cubicExponent02 ∨ e = cubicExponent03 ∨
          e = cubicExponent11 ∨ e = cubicExponent12 ∨
          e = cubicExponent21 := by
  native_decide

theorem quarticExponent_mem_shadow_secondVariableTriangleErase01_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentSecondVariableTriangleErase01 →
        e = quarticExponent02 ∨ e = quarticExponent03 ∨
          e = quarticExponent04 ∨ e = quarticExponent11 ∨
          e = quarticExponent12 ∨ e = quarticExponent13 ∨
          e = quarticExponent21 ∨ e = quarticExponent22 ∨
          e = quarticExponent31 := by
  native_decide

/-- On a minimal product space, its exact finite monomial shadow is a set
of injective coefficient coordinates. -/
theorem ReducedCubicShadowData.eq_zero_of_shadow_bounded_coeff_zero_second01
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

theorem mvPolynomial_coeff_mul_C (m : Fin 2 →₀ ℕ) (a : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.coeff m (p * MvPolynomial.C a) =
      MvPolynomial.coeff m p * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

/-- Two tagged cubics agree once they agree on every bounded cubic exponent. -/
theorem cubic_eq_of_bounded_coeff_eq (f g : Form 3)
    (h : ∀ e : CubicExponent,
      f.1.coeff (boundedExponentFinsupp e) =
        g.1.coeff (boundedExponentFinsupp e)) :
    f = g := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro s
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 3
  · rw [← boundedExponentFinsupp_ofFinsupp 3 s hsLe]
    exact h _
  · rw [form_coeff_eq_zero_of_visibleDegree_gt f s (by omega),
      form_coeff_eq_zero_of_visibleDegree_gt g s (by omega)]

/-- The `y³` row is `(y - p z)` times the `y²z` row. -/
theorem ReducedCubicShadowData.secondVariableErase01_q03_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he03 : cubicExponent03 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q03 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
    let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
    formMul q03 homogenizingLinearForm -
        formMul q02 (variableLinearForm 1) +
        p • formMul q02 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q03 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
  let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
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
      p • formMul q02 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent03 he03)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
    · exact Submodule.smul_mem _ p (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rw [hshape] at he
    rcases quarticExponent_mem_shadow_secondVariableTriangleErase01_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        hzero q03 cubicExponent03 cubicExponent02 he03 he02 rfl
          (by native_decide), hq02_02]
      simp [p]
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq02_02,
        boundedExponentFinsupp_quartic03, hq03_03,
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq02_10,
        boundedExponentFinsupp_quartic11,
        hzero q03 cubicExponent03 cubicExponent11 he03 he11 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide),
        boundedExponentFinsupp_quartic12,
        hzero q03 cubicExponent03 cubicExponent12 he03 he12 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq02_20,
        boundedExponentFinsupp_quartic21,
        hzero q03 cubicExponent03 cubicExponent21 he03 he21 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q03 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq02_30,
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero_second01 hcard hFP hFcoeff

/-- The `x²y` row is `(x - v z)` times the `xyz` row. -/
theorem ReducedCubicShadowData.secondVariableErase01_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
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
    let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
    formMul q21 homogenizingLinearForm -
        formMul q11 (variableLinearForm 0) +
        v • formMul q11 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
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
      formMul q11 (variableLinearForm 0) +
      v • formMul q11 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent21 he21)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
    · exact Submodule.smul_mem _ v (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rw [hshape] at he
    rcases quarticExponent_mem_shadow_secondVariableTriangleErase01_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hzero q21 cubicExponent21 cubicExponent02 he21 he02 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hzero q21 cubicExponent21 cubicExponent03 he21 he03 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q21 cubicExponent21 cubicExponent11 he21 he11 rfl
          (by native_decide), hq11_11]
      simp [v]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide),
        boundedExponentFinsupp_quartic12,
        hzero q21 cubicExponent21 cubicExponent12 he21 he12 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq11_11,
        boundedExponentFinsupp_quartic21, hq21_21,
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent12 he11 he12 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero_second01 hcard hFP hFcoeff

/-- The `xy²` row is `(y - u z)` times the `xyz` row minus `v z` times the
`y²z` row. -/
theorem ReducedCubicShadowData.secondVariableErase01_q12_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he12 : cubicExponent12 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q12 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
    let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
    let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
    formMul q12 homogenizingLinearForm -
        formMul q11 (variableLinearForm 1) +
        u • formMul q11 homogenizingLinearForm +
        v • formMul q02 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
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
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_20 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent20 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q12 homogenizingLinearForm -
      formMul q11 (variableLinearForm 1) +
      u • formMul q11 homogenizingLinearForm +
      v • formMul q02 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.sub_mem
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent12 he12)).2 (by simp)
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
      · exact Submodule.smul_mem _ u (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
    · exact Submodule.smul_mem _ v (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rw [hshape] at he
    rcases quarticExponent_mem_shadow_secondVariableTriangleErase01_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic02,
        hzero q12 cubicExponent12 cubicExponent02 he12 he02 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide), hq02_02]
      simp [v]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide),
        boundedExponentFinsupp_quartic03,
        hzero q12 cubicExponent12 cubicExponent03 he12 he03 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q12 cubicExponent12 cubicExponent11 he12 he11 rfl
          (by native_decide), hq11_11,
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide)]
      simp [u]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11,
        boundedExponentFinsupp_quartic12, hq12_12, hq11_12,
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12,
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20,
        boundedExponentFinsupp_quartic21,
        hzero q12 cubicExponent12 cubicExponent21 he12 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q12 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq11_30,
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero_second01 hcard hFP hFcoeff

/-- The overlap syzygy between the `xyz` row and the `y²z` row. -/
theorem ReducedCubicShadowData.secondVariableErase01_overlap_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
    let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
    let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
    formMul q11 (variableLinearForm 1) -
        formMul q02 (variableLinearForm 0) -
        (u - p) • formMul q11 homogenizingLinearForm -
        v • formMul q02 homogenizingLinearForm = 0 := by
  classical
  dsimp only
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
  let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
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
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_20 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent20 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 := formMul q11 (variableLinearForm 1) -
      formMul q02 (variableLinearForm 0) -
      (u - p) • formMul q11 homogenizingLinearForm -
      v • formMul q02 homogenizingLinearForm
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · apply Submodule.sub_mem
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
        · exact formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp)
      · exact Submodule.smul_mem _ (u - p) (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
    · exact Submodule.smul_mem _ v (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent02 he02)).2 (by simp))
  have hFcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rw [hshape] at he
    rcases quarticExponent_mem_shadow_secondVariableTriangleErase01_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic02,
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide), hq02_02]
      simp [v]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
          (by native_decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic03,
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent04
          cubicExponent03 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
          (by native_decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11, hq11_11,
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide)]
      simp [u, p]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11,
        coeff_formMul_variable_at_bounded q02 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq02_02,
        boundedExponentFinsupp_quartic12, hq11_12,
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12,
        coeff_formMul_variable_at_bounded q02 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20,
        coeff_formMul_variable_at_bounded q02 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
          (by native_decide),
        boundedExponentFinsupp_quartic21,
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        coeff_formMul_variable_at_bounded q02 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide), hq11_30,
        coeff_formMul_variable_at_bounded q02 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q02 _
          (by rw [boundedExponentFinsupp_sum]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero_second01 hcard hFP hFcoeff

/-- The two hidden tail coefficients forced by the overlap syzygy:
`q₀₂[z³] = (p - u) u` and `q₁₁[z³] = u v`. -/
theorem ReducedCubicShadowData.secondVariableErase01_tail_coefficients
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he02 : cubicExponent02 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q02 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
    let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
    let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
    q02.1.coeff (boundedExponentFinsupp cubicExponent00) = (p - u) * u ∧
      q11.1.coeff (boundedExponentFinsupp cubicExponent00) = u * v := by
  classical
  dsimp only
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
  let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
  have hq02_10 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent02 cubicExponent10 he02
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hrel : formMul q11 (variableLinearForm 1) -
      formMul q02 (variableLinearForm 0) -
      (u - p) • formMul q11 homogenizingLinearForm -
      v • formMul q02 homogenizingLinearForm = 0 := by
    simpa [q02, q11, p, u, v] using
      D.secondVariableErase01_overlap_relation hshape hcard
  constructor
  · have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent10)) hrel
    simp only [Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing, Submodule.coe_zero,
      MvPolynomial.coeff_zero] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q02 quarticExponent10
        cubicExponent00 0 (by intro i; fin_cases i <;> decide),
      boundedExponentFinsupp_quartic10, hq02_10] at hcoeff
    have hcoeff' : 0 - q02.1.coeff (boundedExponentFinsupp cubicExponent00) -
        (u - p) * u - v * 0 = 0 := by simpa [u] using hcoeff
    linear_combination -hcoeff'
  · have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent01)) hrel
    simp only [Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing, Submodule.coe_zero,
      MvPolynomial.coeff_zero] at hcoeff
    rw [coeff_formMul_variable_at_bounded q11 quarticExponent01
        cubicExponent00 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_eq_zero_of_coordinate_zero q02 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      boundedExponentFinsupp_quartic01] at hcoeff
    have hcoeff' : q11.1.coeff (boundedExponentFinsupp cubicExponent00) - 0 -
        (u - p) * v - v * p = 0 := by simpa [v, p] using hcoeff
    linear_combination hcoeff'

set_option linter.unusedSimpArgs false in
/-- Deleting the `yz²` pivot from the second-coordinate minimal triangle
still leaves a five-dimensional cubic subspace with a common linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_secondVariableErase01
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangleErase01)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he02 : cubicExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he03 : cubicExponent03 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he12 : cubicExponent12 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent02 he02)).1 : Form 3)
  let q03 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent03 he03)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q12 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent12 he12)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let p : ℝ := q02.1.coeff (boundedExponentFinsupp cubicExponent01)
  let u : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent10)
  let v : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent01)
  let z : Form 1 := homogenizingLinearForm
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let ell : Form 1 := y + u • z
  let ellx : Form 1 := x + v • z
  let pu : ℝ := p - u
  let elly : Form 1 := y + pu • z
  let h11 : Form 2 := formMul ellx z
  let h02 : Form 2 := formMul elly z
  let h03 : Form 2 := formMul (y - p • z) elly
  let h21 : Form 2 := formMul (x - v • z) ellx
  let h12 : Form 2 := formMul (y - u • z) ellx - v • h02
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq02_02 : q02.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 1 := by
    simpa [q02] using D.coeff_basisIndexOfExponent_self cubicExponent02 he02
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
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
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_20 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent20 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent30 he11
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  obtain ⟨hq02_00, hq11_00⟩ :
      q02.1.coeff (boundedExponentFinsupp cubicExponent00) = (p - u) * u ∧
        q11.1.coeff (boundedExponentFinsupp cubicExponent00) = u * v := by
    simpa [q02, q11, p, u, v] using
      D.secondVariableErase01_tail_coefficients hshape hcard
  -- Reconstruct the two generating rows from their coefficients.
  have hf11 : q11 = formMul ell h11 := by
    apply cubic_eq_of_bounded_coeff_eq
    intro e
    rcases cubicExponent_cases e with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq11_00]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent00]
    · simp [ell, h11, ellx, x, y, z, v, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent01]
    · rw [hzero q11 cubicExponent11 cubicExponent02 he11 he02 rfl
        (by native_decide)]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent02]
    · rw [hzero q11 cubicExponent11 cubicExponent03 he11 he03 rfl
        (by native_decide)]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent03]
    · simp [ell, h11, ellx, x, y, z, u, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent10]
    · rw [hq11_11]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent11]
    · rw [hq11_12]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent12]
    · rw [hq11_20]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent20]
    · rw [hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
        (by native_decide)]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent21]
    · rw [hq11_30]
      simp [ell, h11, ellx, x, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent30]
  have hf02 : q02 = formMul ell h02 := by
    apply cubic_eq_of_bounded_coeff_eq
    intro e
    rcases cubicExponent_cases e with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq02_00]
      change pu * u = _
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent00]
      ring
    · simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent01]
      simp [pu, p, cubicExponent01]
    · rw [hq02_02]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent02]
    · rw [hzero q02 cubicExponent02 cubicExponent03 he02 he03 rfl
        (by native_decide)]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent03]
    · rw [hq02_10]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent10]
    · rw [hzero q02 cubicExponent02 cubicExponent11 he02 he11 rfl
        (by native_decide)]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent11]
    · rw [hzero q02 cubicExponent02 cubicExponent12 he02 he12 rfl
        (by native_decide)]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent12]
    · rw [hq02_20]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent20]
    · rw [hzero q02 cubicExponent02 cubicExponent21 he02 he21 rfl
        (by native_decide)]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent21]
    · rw [hq02_30]
      simp [ell, h02, elly, y, z, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul, add_mul, mul_add,
        MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_mul_X',
        MvPolynomial.coeff_C_mul, mvPolynomial_coeff_mul_C, Finsupp.ext_iff,
        Fin.forall_fin_two, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        cubicExponent30]
  -- The remaining rows follow from the exact relations.
  have h03zero : formMul q03 z - formMul q02 y + p • formMul q02 z = 0 := by
    simpa [q02, q03, z, y, p] using
      D.secondVariableErase01_q03_relation hshape hcard
  have h21zero : formMul q21 z - formMul q11 x + v • formMul q11 z = 0 := by
    simpa [q11, q21, z, x, v] using
      D.secondVariableErase01_q21_relation hshape hcard
  have h12zero : formMul q12 z - formMul q11 y + u • formMul q11 z +
      v • formMul q02 z = 0 := by
    simpa [q02, q11, q12, z, y, u, v] using
      D.secondVariableErase01_q12_relation hshape hcard
  have hv02 := congrArg Subtype.val hf02
  have hv11 := congrArg Subtype.val hf11
  have hf03 : q03 = formMul ell h03 := by
    have hv03 := congrArg Subtype.val h03zero
    apply Subtype.ext
    simp [ell, h03, h02, elly, pu, z, y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv03 hv02 ⊢
    rw [hv02] at hv03
    linear_combination hv03
  have hf21 : q21 = formMul ell h21 := by
    have hv21 := congrArg Subtype.val h21zero
    apply Subtype.ext
    simp [ell, h21, h11, ellx, z, x, y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv21 hv11 ⊢
    rw [hv11] at hv21
    linear_combination hv21
  have hf12 : q12 = formMul ell h12 := by
    have hv12 := congrArg Subtype.val h12zero
    apply Subtype.ext
    simp [ell, h12, h02, h11, ellx, elly, pu, z, x, y, formMul,
      homogenizingLinearForm,
      variableLinearForm, MvPolynomial.smul_eq_C_mul] at hv12 hv11 hv02 ⊢
    rw [hv11, hv02] at hv12
    linear_combination hv12
  have hell : ell ≠ 0 := by
    intro hz
    have hzval := congrArg (fun f : Form 1 ↦
      f.1.coeff (Finsupp.single 1 1)) hz
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [ell, y, z, variableLinearForm, homogenizingLinearForm,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_X',
      MvPolynomial.coeff_C, hne] at hzval
  apply D.hasCommonLinearFactor_of_basis ell hell
  intro i
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heTriangle : e ∈ cubicExponentSecondVariableTriangleErase01 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_secondVariableTriangleErase01_cases e heTriangle with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨h02, hf02⟩
  · exact ⟨h03, hf03⟩
  · exact ⟨h11, hf11⟩
  · exact ⟨h12, hf12⟩
  · exact ⟨h21, hf21⟩

end TernarySextic
