import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveSecond21

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The first-coordinate equality triangle with the `xy²` pivot removed. -/

theorem cubicExponent_mem_firstVariableTriangleErase12_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentFirstVariableTriangleErase12 →
        e = cubicExponent10 ∨ e = cubicExponent11 ∨
          e = cubicExponent20 ∨ e = cubicExponent21 ∨
          e = cubicExponent30 := by
  native_decide

theorem quarticExponent_mem_shadow_firstVariableTriangleErase12_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentFirstVariableTriangleErase12 →
        e = quarticExponent10 ∨ e = quarticExponent11 ∨
          e = quarticExponent12 ∨ e = quarticExponent20 ∨
          e = quarticExponent21 ∨ e = quarticExponent22 ∨
          e = quarticExponent30 ∨ e = quarticExponent31 ∨
          e = quarticExponent40 := by
  native_decide

/-- On a minimal product space, its exact finite monomial shadow is a set
of injective coefficient coordinates. -/
theorem ReducedCubicShadowData.eq_zero_of_shadow_bounded_coeff_zero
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

/-- The bottom visible overlap survives deletion of the `xy²` pivot. -/
theorem ReducedCubicShadowData.firstVariableErase12_q11_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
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
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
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
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq10_12 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent10 cubicExponent12 he10
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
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
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hq10_10,
        hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
          (by native_decide),
        hq11_12]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq10_12]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q10 cubicExponent10 cubicExponent21 he10 he21 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30,
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hzero q10 cubicExponent10 cubicExponent30 he10 he30 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact sub_eq_zero.mp
    (D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
      hsubset hcard hFP hFcoeff)

/-- The bottom row has visible degree at most two; its only possible cubic
tail is killed by the surviving `q₁₁` overlap. -/
theorem ReducedCubicShadowData.firstVariableErase12_q10_totalDegree_le_two
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    q10.1.totalDegree ≤ 2 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  have h11 : formMul q11 homogenizingLinearForm =
      formMul q10 (variableLinearForm 1) := by
    simpa [q10, q11] using D.firstVariableErase12_q11_relation hshape hcard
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
  apply cubic_totalDegree_le_two_of_degree_three_coeff_zero q10
  intro s hs
  have hsLe : s.sum (fun _ n ↦ n) ≤ 3 := hs.le
  generalize htDef : boundedExponentPairOfFinsupp 3 s hsLe = t
  have htFinsupp : boundedExponentFinsupp t = s := by
    rw [← htDef]
    exact boundedExponentFinsupp_ofFinsupp 3 s hsLe
  have htDegree : (t.1 0).val + (t.1 1).val = 3 := by
    rw [← htFinsupp, boundedExponentFinsupp_sum] at hs
    exact hs
  rw [← htFinsupp]
  rcases cubicExponent_degree_three_cases t htDegree with
    rfl | rfl | rfl | rfl
  · exact hq10_03
  · simpa [q10] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent10 cubicExponent12 he10
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  · simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent21 he10 he21 (by native_decide)
  · simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent30 he10 he30 (by native_decide)

/-- Row reduction expresses `q₂₀` through the bottom two rows, with one
extra `q₁₁ y` term accounting for the missing `xy²` pivot. -/
theorem ReducedCubicShadowData.firstVariableErase12_q20_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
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
    let c : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent02)
    let d : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
    formMul q20 homogenizingLinearForm -
        formMul q10 (variableLinearForm 0) +
        a • formMul q10 homogenizingLinearForm +
        b • formMul q11 homogenizingLinearForm +
        (c - d) • formMul q11 (variableLinearForm 1) = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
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
  let c : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent02)
  let d : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hq10deg : q10.1.totalDegree ≤ 2 := by
    simpa [q10] using
      D.firstVariableErase12_q10_totalDegree_le_two hshape hcard
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq10_03 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent03) = 0 := by
    apply form_coeff_eq_zero_of_totalDegree_lt q10
    rw [boundedExponentFinsupp_sum]
    norm_num [cubicExponent03]
    omega
  have hq10_12 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    apply form_coeff_eq_zero_of_totalDegree_lt q10
    rw [boundedExponentFinsupp_sum]
    norm_num [cubicExponent12]
    omega
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq20_12 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent12) = d := rfl
  let F : Form 4 := formMul q20 homogenizingLinearForm -
      formMul q10 (variableLinearForm 0) +
      a • formMul q10 homogenizingLinearForm +
      b • formMul q11 homogenizingLinearForm +
      (c - d) • formMul q11 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · apply Submodule.sub_mem
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2
                (by simp)
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2
                (by simp)
        · exact Submodule.smul_mem _ a (formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2
              (by simp))
      · exact Submodule.smul_mem _ b (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
            (by simp))
    · exact Submodule.smul_mem _ (c - d) (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
          (by simp))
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
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
          (by native_decide),
        hq10_10,
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide)]
      simp [a]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
          (by native_decide),
        hq11_11,
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide)]
      simp [b]
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hq20_12,
        hq10_12,
        hq11_12,
        hq11_11]
      simp only [c, d, smul_eq_mul]
      ring
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent13
          cubicExponent03 0 (by intro i; fin_cases i <;> decide), hq10_03,
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent13
          cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hq10_10,
        hq20_20,
        hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hzero q20 cubicExponent20 cubicExponent21 he20 he21 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent21 he10 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide), hq10_12,
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      simp
    · rw [coeff_formMul_variable_at_bounded q10 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30,
        hzero q20 cubicExponent20 cubicExponent30 he20 he30 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent30 he10 he30 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q10 cubicExponent10 cubicExponent21 he10 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        hzero q10 cubicExponent10 cubicExponent30 he10 he30 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
  exact D.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
    hsubset hcard hFP hFcoeff

/-- The `q₂₁` row is the second-coordinate multiple of `q₂₀`, up to
the unique missing-pivot tail. -/
theorem ReducedCubicShadowData.firstVariableErase12_q21_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he21 : cubicExponent21 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let q21 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
    let e : ℝ := q21.1.coeff (boundedExponentFinsupp cubicExponent12)
    formMul q21 homogenizingLinearForm -
        formMul q20 (variableLinearForm 1) -
        e • formMul q11 (variableLinearForm 1) = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let e : ℝ := q21.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq21_21 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent21) = 1 := by
    simpa [q21] using D.coeff_basisIndexOfExponent_self cubicExponent21 he21
  have hzero : ∀ (q : Form 3) (e0 e' : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he' : e' ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e' ≠ e0 → q.1.coeff (boundedExponentFinsupp e') = 0 := by
    intro q e0 e' he0 he' hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e' he0 he' hne.symm
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq21_12 : q21.1.coeff
      (boundedExponentFinsupp cubicExponent12) = e := rfl
  let F : Form 4 := formMul q21 homogenizingLinearForm -
      formMul q20 (variableLinearForm 1) -
      e • formMul q11 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent21 he21)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
    · exact Submodule.smul_mem _ e (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
  have hFcoeff : ∀ t : QuarticExponent,
      t ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp t) = 0 := by
    intro t ht
    rw [hshape] at ht
    rcases quarticExponent_mem_shadow_firstVariableTriangleErase12_cases t ht with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hzero q21 cubicExponent21 cubicExponent10 he21 he10 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide),
        hzero q21 cubicExponent21 cubicExponent11 he21 he11 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
          (by native_decide),
        hq11_11,
        hq21_12]
      simp
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hzero q21 cubicExponent21 cubicExponent20 he21 he20 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hq20_20,
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide),
        hq21_21]
      simp
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent21 he20 he21 rfl
          (by native_decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30,
        hzero q21 cubicExponent21 cubicExponent30 he21 he30 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent30 he20 he30 rfl
          (by native_decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      norm_num
    · rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero hcard hFP hFcoeff

/-- The two missing-pivot coefficients in the bottom and square rows are
forced to vanish. -/
theorem ReducedCubicShadowData.firstVariableErase12_missing_coefficients_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    q10.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent12) = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
  let c : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent02)
  let d : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  let e : ℝ := q21.1.coeff (boundedExponentFinsupp cubicExponent12)
  have h11 : formMul q11 homogenizingLinearForm =
      formMul q10 (variableLinearForm 1) := by
    simpa [q10, q11] using D.firstVariableErase12_q11_relation hshape hcard
  have h20zero : formMul q20 homogenizingLinearForm -
      formMul q10 (variableLinearForm 0) +
      a • formMul q10 homogenizingLinearForm +
      b • formMul q11 homogenizingLinearForm +
      (c - d) • formMul q11 (variableLinearForm 1) = 0 := by
    simpa [q10, q11, q20, a, b, c, d] using
      D.firstVariableErase12_q20_relation hshape hcard
  have h21zero : formMul q21 homogenizingLinearForm -
      formMul q20 (variableLinearForm 1) -
      e • formMul q11 (variableLinearForm 1) = 0 := by
    simpa [q11, q20, q21, e] using
      D.firstVariableErase12_q21_relation hshape hcard
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hd : d = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent13)) h21zero
    simp only [Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing] at hcoeff
    rw [form_coeff_eq_zero_of_visibleDegree_gt q21 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12]
      at hcoeff
    simpa [d] using hcoeff.symm
  have hq11_03 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent03) = c := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp cubicExponent03)) h11
    simp only [coeff_formMul_homogenizing,
      coeff_formMul_variable_at_bounded q10 cubicExponent03
        cubicExponent02 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    simpa [c] using hcoeff
  have hcprod : (c - d) * c = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) h20zero
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing] at hcoeff
    rw [form_coeff_eq_zero_of_visibleDegree_gt q20 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      form_coeff_eq_zero_of_visibleDegree_gt q10 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      form_coeff_eq_zero_of_visibleDegree_gt q11 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide), hq11_03]
      at hcoeff
    simpa using hcoeff
  have hc : c = 0 := by
    rw [hd, sub_zero] at hcprod
    exact mul_self_eq_zero.mp hcprod
  exact ⟨by simpa [c] using hc, by simpa [d] using hd⟩

/-- After the missing coefficients vanish, the bottom row is a tagged
linear form. -/
theorem ReducedCubicShadowData.firstVariableErase12_q10_totalDegree_le_one
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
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
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  have hq10deg : q10.1.totalDegree ≤ 2 := by
    simpa [q10] using
      D.firstVariableErase12_q10_totalDegree_le_two hshape hcard
  have hq10_02 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q10] using
      (D.firstVariableErase12_missing_coefficients_zero hshape hcard).1
  have hmember : ∀ e : CubicExponent, e ∈ D.exponentSet →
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
    · apply form_coeff_eq_zero_of_totalDegree_lt q10
      rw [boundedExponentFinsupp_sum]
      norm_num [cubicExponent03]
      omega
    · exact hmember cubicExponent11 he11 (by native_decide)
    · apply form_coeff_eq_zero_of_totalDegree_lt q10
      rw [boundedExponentFinsupp_sum]
      norm_num [cubicExponent12]
      omega
    · exact hmember cubicExponent20 he20 (by native_decide)
    · exact hmember cubicExponent21 he21 (by native_decide)
    · exact hmember cubicExponent30 he30 (by native_decide)
  · exact form_coeff_eq_zero_of_visibleDegree_gt q10 s (by omega)

/-- The last square row reduces through the already controlled bottom and
middle rows. -/
theorem ReducedCubicShadowData.firstVariableErase12_q30_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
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
    let he30 : cubicExponent30 ∈ D.exponentSet := by
      rw [hshape]
      native_decide
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let q30 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
    let A : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
    let B : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
    let T : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
    let S : ℝ := q30.1.coeff (boundedExponentFinsupp cubicExponent12)
    formMul q30 homogenizingLinearForm -
        formMul q20 (variableLinearForm 0) +
        A • formMul q10 homogenizingLinearForm +
        B • formMul q11 homogenizingLinearForm +
        (T - S) • formMul q11 (variableLinearForm 1) = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q30 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
  let A : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
  let B : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
  let T : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
  let S : ℝ := q30.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq30_30 : q30.1.coeff
      (boundedExponentFinsupp cubicExponent30) = 1 := by
    simpa [q30] using D.coeff_basisIndexOfExponent_self cubicExponent30 he30
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hq10_12 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    apply form_coeff_eq_zero_of_totalDegree_lt q10
    rw [boundedExponentFinsupp_sum]
    have hdeg : q10.1.totalDegree ≤ 1 := by
      simpa [q10] using
        D.firstVariableErase12_q10_totalDegree_le_one hshape hcard
    norm_num [cubicExponent12]
    omega
  have hq11_12 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq20_12 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q20] using
      (D.firstVariableErase12_missing_coefficients_zero hshape hcard).2
  have hq30_12 : q30.1.coeff
      (boundedExponentFinsupp cubicExponent12) = S := rfl
  let F : Form 4 := formMul q30 homogenizingLinearForm -
      formMul q20 (variableLinearForm 0) +
      A • formMul q10 homogenizingLinearForm +
      B • formMul q11 homogenizingLinearForm +
      (T - S) • formMul q11 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · apply Submodule.sub_mem
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent30 he30)).2
                (by simp)
          · exact formMul_mem_submoduleProduct
              (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2
                (by simp)
        · exact Submodule.smul_mem _ A (formMul_mem_submoduleProduct
            (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2
              (by simp))
      · exact Submodule.smul_mem _ B (formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
            (by simp))
    · exact Submodule.smul_mem _ (T - S) (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2
          (by simp))
  have hFcoeff : ∀ t : QuarticExponent,
      t ∈ cubicExponentShadow D.exponentSet →
        F.1.coeff (boundedExponentFinsupp t) = 0 := by
    intro t ht
    rw [hshape] at ht
    rcases quarticExponent_mem_shadow_firstVariableTriangleErase12_cases t ht with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [F, Submodule.coe_add, Submodule.coe_sub,
      Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10,
        hzero q30 cubicExponent30 cubicExponent10 he30 he10 rfl
          (by native_decide),
        hq10_10,
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide)]
      simp [A]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic11,
        hzero q30 cubicExponent30 cubicExponent11 he30 he11 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent11 he10 he11 rfl
          (by native_decide),
        hq11_11,
        hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
          (by native_decide)]
      simp [B]
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic12,
        hq30_12,
        hq10_12,
        hq11_12,
        hq11_11]
      simp only [T, S, smul_eq_mul]
      ring
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20,
        hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
          (by native_decide),
        hzero q30 cubicExponent30 cubicExponent20 he30 he20 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent20 he10 he20 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide),
        boundedExponentFinsupp_quartic21,
        hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
          (by native_decide),
        hzero q30 cubicExponent30 cubicExponent21 he30 he21 rfl
          (by native_decide),
        hzero q10 cubicExponent10 cubicExponent21 he10 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent20 he11 he20 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent22
          cubicExponent12 0 (by intro i; fin_cases i <;> decide), hq20_12,
        form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent22
          cubicExponent21 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent21 he11 he21 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30,
        hq20_20,
        hq30_30,
        hzero q10 cubicExponent10 cubicExponent30 he10 he30 rfl
          (by native_decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent31
          cubicExponent21 0 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent21 he20 he21 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_at_bounded q11 quarticExponent31
          cubicExponent30 1 (by intro i; fin_cases i <;> decide),
        hzero q11 cubicExponent11 cubicExponent30 he11 he30 rfl
          (by native_decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q20 quarticExponent40
          cubicExponent30 0 (by intro i; fin_cases i <;> decide),
        hzero q20 cubicExponent20 cubicExponent30 he20 he30 rfl
          (by native_decide),
        form_coeff_eq_zero_of_visibleDegree_gt q30 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q10 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        form_coeff_eq_zero_of_visibleDegree_gt q11 _
          (by rw [boundedExponentFinsupp_sum]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  exact D.eq_zero_of_shadow_bounded_coeff_zero hcard hFP hFcoeff

/-- The five reduced rows in the `xy²`-missing equality shape share one
nonzero tagged linear factor, namely the bottom row itself. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_firstVariableErase12
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangleErase12)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he30 : cubicExponent30 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  let q30 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent30 he30)).1 : Form 3)
  have hq10deg : q10.1.totalDegree ≤ 1 := by
    simpa [q10] using
      D.firstVariableErase12_q10_totalDegree_le_one hshape hcard
  let ell : Form 1 := ⟨q10.1, hq10deg⟩
  let z : Form 1 := homogenizingLinearForm
  let x : Form 1 := variableLinearForm 0
  let y : Form 1 := variableLinearForm 1
  let z2 : Form 2 := formMul z z
  let yz : Form 2 := formMul y z
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent00)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent01)
  let c : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent02)
  let d : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  let e : ℝ := q21.1.coeff (boundedExponentFinsupp cubicExponent12)
  let A : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent00)
  let B : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent01)
  let T : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent02)
  let S : ℝ := q30.1.coeff (boundedExponentFinsupp cubicExponent12)
  let p20 : Form 1 := x - a • z - b • y
  let p20z : Form 2 := formMul p20 z
  let p21 : Form 2 := formMul (p20 + e • y) y
  let p30 : Form 2 := formMul p20 x - A • z2 - B • yz - (T - S) • formMul y y
  have hmissing := D.firstVariableErase12_missing_coefficients_zero hshape hcard
  have hc : c = 0 := by simpa [q10, c] using hmissing.1
  have hd : d = 0 := by simpa [q20, d] using hmissing.2
  have h11 : formMul q11 z = formMul q10 y := by
    simpa [q10, q11, z, y] using
      D.firstVariableErase12_q11_relation hshape hcard
  have h20zero : formMul q20 z - formMul q10 x + a • formMul q10 z +
      b • formMul q11 z + (c - d) • formMul q11 y = 0 := by
    simpa [q10, q11, q20, z, x, y, a, b, c, d] using
      D.firstVariableErase12_q20_relation hshape hcard
  have h20 : formMul q20 z = formMul q10 x - a • formMul q10 z -
      b • formMul q11 z := by
    rw [hc, hd, sub_zero, zero_smul, add_zero] at h20zero
    apply sub_eq_zero.mp
    calc
      formMul q20 z - (formMul q10 x - a • formMul q10 z -
          b • formMul q11 z) =
          formMul q20 z - formMul q10 x + a • formMul q10 z +
            b • formMul q11 z := by abel
      _ = 0 := h20zero
  have h21zero : formMul q21 z - formMul q20 y - e • formMul q11 y = 0 := by
    simpa [q11, q20, q21, z, y, e] using
      D.firstVariableErase12_q21_relation hshape hcard
  have h21 : formMul q21 z = formMul q20 y + e • formMul q11 y := by
    apply sub_eq_zero.mp
    calc
      formMul q21 z - (formMul q20 y + e • formMul q11 y) =
          formMul q21 z - formMul q20 y - e • formMul q11 y := by abel
      _ = 0 := h21zero
  have h30zero : formMul q30 z - formMul q20 x + A • formMul q10 z +
      B • formMul q11 z + (T - S) • formMul q11 y = 0 := by
    simpa [q10, q11, q20, q30, z, x, y, A, B, T, S] using
      D.firstVariableErase12_q30_relation hshape hcard
  have h30 : formMul q30 z = formMul q20 x - A • formMul q10 z -
      B • formMul q11 z - (T - S) • formMul q11 y := by
    apply sub_eq_zero.mp
    calc
      formMul q30 z - (formMul q20 x - A • formMul q10 z -
          B • formMul q11 z - (T - S) • formMul q11 y) =
          formMul q30 z - formMul q20 x + A • formMul q10 z +
            B • formMul q11 z + (T - S) • formMul q11 y := by abel
      _ = 0 := h30zero
  have hf10 : q10 = formMul ell z2 := by
    apply Subtype.ext
    simp [ell, z2, z, formMul, homogenizingLinearForm]
  have hf11 : q11 = formMul ell yz := by
    have hv := congrArg Subtype.val h11
    apply Subtype.ext
    simpa [ell, yz, z, y, formMul, homogenizingLinearForm] using hv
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
  have hf21 : q21 = formMul ell p21 := by
    have hv21 := congrArg Subtype.val h21
    have hv20 := congrArg Subtype.val hf20
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, p21, p20z, p20, yz, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv21 hv20 hv11 ⊢
    rw [hv21, hv20, hv11]
    ring
  have hf30 : q30 = formMul ell p30 := by
    have hv30 := congrArg Subtype.val h30
    have hv20 := congrArg Subtype.val hf20
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, p30, p20z, p20, z2, yz, z, x, y, formMul,
      homogenizingLinearForm, variableLinearForm,
      MvPolynomial.smul_eq_C_mul] at hv30 hv20 hv11 ⊢
    rw [hv30, hv20, hv11]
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
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e'
  have he : e' ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heShape : e' ∈ cubicExponentFirstVariableTriangleErase12 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e' he = i :=
    D.basisIndexOfExponent_eq_of_total e' he i heDef
  rcases cubicExponent_mem_firstVariableTriangleErase12_cases e' heShape with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf10⟩
  · exact ⟨yz, hf11⟩
  · exact ⟨p20z, hf20⟩
  · exact ⟨p21, hf21⟩
  · exact ⟨p30, hf30⟩

end TernarySextic
