import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveHidden20

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The hidden-coordinate equality triangle with the `y²z` pivot removed. -/

theorem cubicExponent_mem_homogenizingTriangleErase02_cases :
    ∀ e : CubicExponent,
      e ∈ cubicExponentHomogenizingTriangleErase02 →
        e = cubicExponent00 ∨ e = cubicExponent01 ∨
          e = cubicExponent10 ∨ e = cubicExponent11 ∨
          e = cubicExponent20 := by
  native_decide

private def quarticExponent00Hidden02 : QuarticExponent := ⟨![0, 0], by decide⟩

private theorem quarticExponent_mem_shadow_homogenizingTriangleErase02_cases :
    ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase02 →
        e = quarticExponent00Hidden02 ∨ e = quarticExponent01 ∨
          e = quarticExponent02 ∨ e = quarticExponent10 ∨
          e = quarticExponent11 ∨ e = quarticExponent12 ∨
          e = quarticExponent20 ∨ e = quarticExponent21 ∨
          e = quarticExponent30 := by
  native_decide

/-- In the hidden triangle missing `y²z`, a product-space element whose
coefficients vanish on the nine shadow monomials is zero. -/
theorem ReducedCubicShadowData.eq_zero_of_homogenizingErase02_shadow_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase02)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase02 →
        f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  rw [hshape] at hleadmem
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

/-- In the hidden triangle missing `y²z`, all cubic tails of the `xz²`,
`xyz` and `x²z` rows vanish. -/
theorem ReducedCubicShadowData.homogenizingErase02_tail_coefficients_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase02)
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
    q10.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent12) = 0 := by
  classical
  dsimp only
  have he00 : cubicExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : cubicExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : cubicExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : cubicExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : cubicExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent01 he01)).1 : Form 3)
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent03)
  let c : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent02)
  let d : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent03)
  let f : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent03)
  let g : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hself : ∀ (q : Form 3) (e : CubicExponent)
      (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e he)).1 : Form 3) →
      q.1.coeff (boundedExponentFinsupp e) = 1 := by
    intro q e he hq
    subst q
    exact D.coeff_basisIndexOfExponent_self e he
  have hzero : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet) (he : e ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      e ≠ e0 → q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 he hq hne
    subst q
    exact D.coeff_basisIndexOfExponent_of_ne e0 e he0 he hne.symm
  have hlt : ∀ (q : Form 3) (e0 e : CubicExponent)
      (he0 : e0 ∈ D.exponentSet),
      q = ((D.basis (D.basisIndexOfExponent e0 he0)).1 : Form 3) →
      boundedExponentFinsupp e0 ≺[MonomialOrder.lex]
        boundedExponentFinsupp e →
      q.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro q e0 e he0 hq horder
    subst q
    exact D.coeff_basisIndexOfExponent_of_lt e0 e he0 horder
  have hq01_01 : q01.1.coeff
      (boundedExponentFinsupp cubicExponent01) = 1 :=
    hself q01 cubicExponent01 he01 rfl
  have hq10_10 : q10.1.coeff
      (boundedExponentFinsupp cubicExponent10) = 1 :=
    hself q10 cubicExponent10 he10 rfl
  have hq11_11 : q11.1.coeff
      (boundedExponentFinsupp cubicExponent11) = 1 :=
    hself q11 cubicExponent11 he11 rfl
  have hq20_20 : q20.1.coeff
      (boundedExponentFinsupp cubicExponent20) = 1 :=
    hself q20 cubicExponent20 he20 rfl
  have hq01_00 := hzero q01 cubicExponent01 cubicExponent00 he01 he00 rfl
    (by native_decide)
  have hq10_00 := hzero q10 cubicExponent10 cubicExponent00 he10 he00 rfl
    (by native_decide)
  have hq10_01 := hzero q10 cubicExponent10 cubicExponent01 he10 he01 rfl
    (by native_decide)
  have hq11_00 := hzero q11 cubicExponent11 cubicExponent00 he11 he00 rfl
    (by native_decide)
  have hq11_01 := hzero q11 cubicExponent11 cubicExponent01 he11 he01 rfl
    (by native_decide)
  have hq11_10 := hzero q11 cubicExponent11 cubicExponent10 he11 he10 rfl
    (by native_decide)
  have hq20_00 := hzero q20 cubicExponent20 cubicExponent00 he20 he00 rfl
    (by native_decide)
  have hq20_01 := hzero q20 cubicExponent20 cubicExponent01 he20 he01 rfl
    (by native_decide)
  have hq20_10 := hzero q20 cubicExponent20 cubicExponent10 he20 he10 rfl
    (by native_decide)
  have hq20_11 := hzero q20 cubicExponent20 cubicExponent11 he20 he11 rfl
    (by native_decide)
  have hq01_02 := hlt q01 cubicExponent01 cubicExponent02 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq01_10 := hlt q01 cubicExponent01 cubicExponent10 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq01_11 := hlt q01 cubicExponent01 cubicExponent11 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq01_20 := hlt q01 cubicExponent01 cubicExponent20 he01 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq10_11 := hlt q10 cubicExponent10 cubicExponent11 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq10_20 := hlt q10 cubicExponent10 cubicExponent20 he10 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_12 := hlt q11 cubicExponent11 cubicExponent12 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq11_20 := hlt q11 cubicExponent11 cubicExponent20 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_21 := hlt q11 cubicExponent11 cubicExponent21 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  have hq11_30 := hlt q11 cubicExponent11 cubicExponent30 he11 rfl
    (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  -- Relation A: `x·q01 - y·q10` forces the `y³` tail of `q10` to vanish.
  let FA : Form 4 := formMul q01 (variableLinearForm 0) -
      formMul q10 (variableLinearForm 1)
  have hFAP : FA ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp)
  have hFAcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase02 →
        FA.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases quarticExponent_mem_shadow_homogenizingTriangleErase02_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [FA, Submodule.coe_sub, MvPolynomial.coeff_sub]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq10_00]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q10 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq10_01]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq01_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq01_01,
        coeff_formMul_variable_at_bounded q10 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq10_10]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq01_02,
        coeff_formMul_variable_at_bounded q10 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq10_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq01_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq01_11,
        coeff_formMul_variable_at_bounded q10 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq10_20]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq01_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  have hFAzero := D.eq_zero_of_homogenizingErase02_shadow_coeff_zero
    hshape hcard hFAP hFAcoeff
  have hb : b = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hFAzero
    change FA.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [FA, Submodule.coe_sub, MvPolynomial.coeff_sub] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q10 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    simpa [b] using hcoeff.symm
  -- Relation B: `z·q11 - x·q01 - c·y·q01` forces the `y³` tail of `q11`.
  let FB : Form 4 := formMul q11 homogenizingLinearForm -
      formMul q01 (variableLinearForm 0) -
      c • formMul q01 (variableLinearForm 1)
  have hFBP : FB ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp)
    · exact Submodule.smul_mem _ c (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent01 he01)).2 (by simp))
  have hFBcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase02 →
        FB.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases quarticExponent_mem_shadow_homogenizingTriangleErase02_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [FB, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      have : boundedExponentFinsupp quarticExponent00Hidden02 =
          boundedExponentFinsupp cubicExponent00 := by
        apply boundedExponentFinsupp_eq_of_values
        intro i
        fin_cases i <;> decide
      rw [this, hq11_00]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq01_00,
        boundedExponentFinsupp_quartic01, hq11_01]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q01 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq01_01,
        boundedExponentFinsupp_quartic02]
      simp [c]
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq01_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic10, hq11_10]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq01_01,
        coeff_formMul_variable_at_bounded q01 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq01_10,
        boundedExponentFinsupp_quartic11, hq11_11]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq01_02,
        coeff_formMul_variable_at_bounded q01 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq01_11,
        boundedExponentFinsupp_quartic12, hq11_12]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq01_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic20, hq11_20]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq01_11,
        coeff_formMul_variable_at_bounded q01 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq01_20,
        boundedExponentFinsupp_quartic21, hq11_21]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q01 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq01_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q01 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        boundedExponentFinsupp_quartic30, hq11_30]
      norm_num
  have hFBzero := D.eq_zero_of_homogenizingErase02_shadow_coeff_zero
    hshape hcard hFBP hFBcoeff
  have hd : d = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent03)) hFBzero
    change FB.1.coeff (boundedExponentFinsupp quarticExponent03) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent03) at hcoeff
    simp only [FB, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      coeff_formMul_homogenizing] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q01 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q01 quarticExponent03
        cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq01_02,
      boundedExponentFinsupp_quartic03] at hcoeff
    simpa [d] using hcoeff
  -- Relation D: `x·q11 - y·q20 - c·y·q11` forces the tails of `q20`.
  let FD : Form 4 := formMul q11 (variableLinearForm 0) -
      formMul q20 (variableLinearForm 1) -
      c • formMul q11 (variableLinearForm 1)
  have hFDP : FD ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
    · exact Submodule.smul_mem _ c (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
  have hFDcoeff : ∀ e : QuarticExponent,
      e ∈ cubicExponentShadow cubicExponentHomogenizingTriangleErase02 →
        FD.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e he
    rcases quarticExponent_mem_shadow_homogenizingTriangleErase02_cases e he
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [FD, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul]
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq20_00,
        coeff_formMul_variable_at_bounded q11 quarticExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq11_00]
      norm_num
    · rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq20_01,
        coeff_formMul_variable_at_bounded q11 quarticExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq11_01]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq11_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq11_01,
        coeff_formMul_variable_at_bounded q20 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq20_10,
        coeff_formMul_variable_at_bounded q11 quarticExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq11_10]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide),
        coeff_formMul_variable_at_bounded q20 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq20_11,
        coeff_formMul_variable_at_bounded q11 quarticExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11]
      simp [c]
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq11_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq11_11,
        coeff_formMul_variable_at_bounded q20 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq20_20,
        coeff_formMul_variable_at_bounded q11 quarticExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20]
      norm_num
    · rw [coeff_formMul_variable_at_bounded q11 quarticExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq11_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      norm_num
  have hFDzero := D.eq_zero_of_homogenizingErase02_shadow_coeff_zero
    hshape hcard hFDP hFDcoeff
  have hg : g = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent13)) hFDzero
    change FD.1.coeff (boundedExponentFinsupp quarticExponent13) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent13) at hcoeff
    simp only [FD, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul] at hcoeff
    rw [coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent03 0 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12] at hcoeff
    have hd' : q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := hd
    rw [hd'] at hcoeff
    simpa [g] using hcoeff.symm
  have hf : f = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
      f.1.coeff (boundedExponentFinsupp quarticExponent04)) hFDzero
    change FD.1.coeff (boundedExponentFinsupp quarticExponent04) =
      (0 : Form 4).1.coeff (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [FD, Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_smul] at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    have hd' : q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := hd
    rw [hd'] at hcoeff
    simpa [f] using hcoeff.symm
  exact ⟨by simpa [b] using hb, by simpa [d] using hd,
    by simpa [f] using hf, by simpa [g] using hg⟩

/-- Every reduced cubic basis vector in the hidden triangle missing `y²z`
has visible degree at most two. -/
theorem ReducedCubicShadowData.homogenizingErase02_basis_totalDegree_le_two
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase02)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    (i : D.index) :
    (((D.basis i).1 : Form 3).1).totalDegree ≤ 2 := by
  classical
  generalize heDef :
    cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e
  have he : e ∈ D.exponentSet := by
    rw [D.exponentSet_eq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heDef⟩
  have heShape : e ∈ cubicExponentHomogenizingTriangleErase02 := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  have htail := D.homogenizingErase02_tail_coefficients_zero hshape hcard
  apply cubic_totalDegree_le_two_of_degree_three_coeff_zero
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
  rcases cubicExponent_mem_homogenizingTriangleErase02_cases e heShape with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
    rcases cubicExponent_degree_three_cases t htDegree with
      rfl | rfl | rfl | rfl
  all_goals
    first
    | simpa using D.coeff_basisIndexOfExponent_of_lt _ _ _ (by
        first
        | exact boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)
        | exact boundedExponentFinsupp_lex_lt_of_second _ _
            (by decide) (by decide))
    | simpa using htail.1
    | simpa using htail.2.1
    | simpa using htail.2.2.1
    | simpa using htail.2.2.2

/-- A five-dimensional minimal hidden-coordinate shadow missing the `y²z`
pivot has the hidden coordinate as a common linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_homogenizingErase02
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangleErase02)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  let q : D.index → Form 2 := fun i ↦
    ⟨(((D.basis i).1 : Form 3).1),
      D.homogenizingErase02_basis_totalDegree_le_two hshape hcard i⟩
  have hbasisFactor : ∀ i : D.index,
      ((D.basis i).1 : Form 3) =
        formMul homogenizingLinearForm (q i) := by
    intro i
    apply Subtype.ext
    simp [q, formMul, homogenizingLinearForm]
  apply D.hasCommonLinearFactor_of_basis homogenizingLinearForm
    homogenizingLinearForm_ne_zero
  intro i
  exact ⟨q i, hbasisFactor i⟩

end TernarySextic
