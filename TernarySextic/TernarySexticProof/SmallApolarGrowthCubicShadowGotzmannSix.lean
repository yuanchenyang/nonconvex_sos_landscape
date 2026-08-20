import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Coefficient recurrences in the six-dimensional minimal cubic-shadow
case. -/

def quarticExponent04 : QuarticExponent := ⟨![0, 4], by decide⟩
def quarticExponent13 : QuarticExponent := ⟨![1, 3], by decide⟩

theorem form_coeff_eq_zero_of_visibleDegree_gt
    {d : ℕ} (f : Form d) (s : Fin 2 →₀ ℕ)
    (hs : d < s.sum (fun _ e ↦ e)) :
    f.1.coeff s = 0 := by
  apply MvPolynomial.notMem_support_iff.mp
  intro hmem
  exact (not_le_of_gt hs) ((MvPolynomial.le_totalDegree hmem).trans f.2)

theorem cubicExponent_mem_homogenizingTriangle_cases :
    ∀ e : CubicExponent, e ∈ cubicExponentHomogenizingTriangle →
      e = cubicExponent00 ∨ e = cubicExponent01 ∨
      e = cubicExponent02 ∨ e = cubicExponent10 ∨
      e = cubicExponent11 ∨ e = cubicExponent20 := by
  native_decide

theorem cubicExponent_degree_three_cases :
    ∀ e : CubicExponent,
      (e.1 0).val + (e.1 1).val = 3 →
        e = cubicExponent03 ∨ e = cubicExponent12 ∨
          e = cubicExponent21 ∨ e = cubicExponent30 := by
  native_decide

theorem ReducedCubicShadowData.basisIndexOfExponent_eq_of_total
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (e : CubicExponent) (he : e ∈ D.exponentSet) (i : D.index)
    (hi : cubicLeadingExponentTotal ((D.basis i).1 : Form 3) = e) :
    D.basisIndexOfExponent e he = i := by
  apply D.leading_injective
  change MonomialOrder.lex.degree
      (((D.basis (D.basisIndexOfExponent e he)).1 : Form 3).1) =
    MonomialOrder.lex.degree (((D.basis i).1 : Form 3).1)
  rw [D.lexDegree_basisIndexOfExponent e he]
  apply Finsupp.ext
  intro j
  rw [cubicLeadingExponentTotal_eq _ (D.basis_ne i)] at hi
  have hij := congrArg (fun t : CubicExponent ↦ (t.1 j).val) hi
  simpa [cubicLeadingExponent_val] using hij.symm

/-- In the hidden-coordinate triangle, the two reduced basis elements with
leading terms `xy` and `x²` satisfy the first overlap relation
`x q₁₁ = y q₂₀`. -/
theorem ReducedCubicShadowData.homogenizing_cross_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent11_mem_homogenizingTriangle
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent20_mem_homogenizingTriangle
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    formMul q11 (variableLinearForm 0) =
      formMul q20 (variableLinearForm 1) := by
  classical
  dsimp only
  have he00 : cubicExponent00 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent00_mem_homogenizingTriangle
  have he01 : cubicExponent01 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent01_mem_homogenizingTriangle
  have he02 : cubicExponent02 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent02_mem_homogenizingTriangle
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent10_mem_homogenizingTriangle
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent11_mem_homogenizingTriangle
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent20_mem_homogenizingTriangle
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  have hq11_00 : q11.1.coeff (boundedExponentFinsupp cubicExponent00) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent00 he11 he00 (by native_decide)
  have hq11_01 : q11.1.coeff (boundedExponentFinsupp cubicExponent01) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent01 he11 he01 (by native_decide)
  have hq11_02 : q11.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent02 he11 he02 (by native_decide)
  have hq11_10 : q11.1.coeff (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent10 he11 he10 (by native_decide)
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq11_20 : q11.1.coeff (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent20 he11 he20 (by native_decide)
  have hq20_00 : q20.1.coeff (boundedExponentFinsupp cubicExponent00) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent00 he20 he00 (by native_decide)
  have hq20_01 : q20.1.coeff (boundedExponentFinsupp cubicExponent01) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent01 he20 he01 (by native_decide)
  have hq20_02 : q20.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent02 he20 he02 (by native_decide)
  have hq20_10 : q20.1.coeff (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent10 he20 he10 (by native_decide)
  have hq20_11 : q20.1.coeff (boundedExponentFinsupp cubicExponent11) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent11 he20 he11 (by native_decide)
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  let F : Form 4 :=
    formMul q11 (variableLinearForm 0) -
      formMul q20 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp)
    · exact formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
  have hFcoeff : ∀ e : CubicExponent,
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e
    rcases cubicExponent_cases e with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 cubicExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq20_00]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 cubicExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq20_01]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q20 cubicExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq20_02]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq11_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq11_01,
        coeff_formMul_variable_at_bounded q20 cubicExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq20_10]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq11_02,
        coeff_formMul_variable_at_bounded q20 cubicExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq20_11]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq11_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq11_11,
        coeff_formMul_variable_at_bounded q20 cubicExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq20_20]
      simp
    · simp only [F, Submodule.coe_sub, MvPolynomial.coeff_sub]
      rw [coeff_formMul_variable_at_bounded q11 cubicExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq11_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q20 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
  have hFzero := D.eq_zero_of_homogenizing_bounded_coeff_zero
    hshape hcard hFP hFcoeff
  exact sub_eq_zero.mp hFzero

/-- The first overlap identifies the two possible tail coefficients and
kills the pure fourth-power tail. -/
theorem ReducedCubicShadowData.homogenizing_cross_coefficients
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent11_mem_homogenizingTriangle
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent20_mem_homogenizingTriangle
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    q11.1.coeff (boundedExponentFinsupp cubicExponent03) =
        q20.1.coeff (boundedExponentFinsupp cubicExponent12) ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
  classical
  dsimp only
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent11_mem_homogenizingTriangle
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent20_mem_homogenizingTriangle
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  have hcross : formMul q11 (variableLinearForm 0) =
      formMul q20 (variableLinearForm 1) := by
    simpa [q11, q20] using D.homogenizing_cross_relation hshape hcard
  constructor
  · have hcoeff := congrArg (fun f : Form 4 ↦
        f.1.coeff (boundedExponentFinsupp quarticExponent13)) hcross
    change (formMul q11 (variableLinearForm 0)).1.coeff
        (boundedExponentFinsupp quarticExponent13) =
      (formMul q20 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent13) at hcoeff
    rw [coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent03 0 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    exact hcoeff
  · have hcoeff := congrArg (fun f : Form 4 ↦
        f.1.coeff (boundedExponentFinsupp quarticExponent04)) hcross
    change (formMul q11 (variableLinearForm 0)).1.coeff
        (boundedExponentFinsupp quarticExponent04) =
      (formMul q20 (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp quarticExponent04) at hcoeff
    rw [coeff_formMul_variable_eq_zero_of_coordinate_zero q11 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q20 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    exact hcoeff.symm

/-- After the first overlap, the reduced `x²` basis vector is forced by
the reduced `x` and `xy` basis vectors throughout the minimal product
space. -/
theorem ReducedCubicShadowData.homogenizing_square_relation
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent10_mem_homogenizingTriangle
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent11_mem_homogenizingTriangle
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent20_mem_homogenizingTriangle
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    let c : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
    formMul q20 homogenizingLinearForm =
      formMul q10 (variableLinearForm 0) +
        c • formMul q11 (variableLinearForm 1) := by
  classical
  dsimp only
  have he00 : cubicExponent00 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent00_mem_homogenizingTriangle
  have he01 : cubicExponent01 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent01_mem_homogenizingTriangle
  have he02 : cubicExponent02 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent02_mem_homogenizingTriangle
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent10_mem_homogenizingTriangle
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent11_mem_homogenizingTriangle
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent20_mem_homogenizingTriangle
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let c : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hq10_00 : q10.1.coeff (boundedExponentFinsupp cubicExponent00) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent00 he10 he00 (by native_decide)
  have hq10_01 : q10.1.coeff (boundedExponentFinsupp cubicExponent01) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent01 he10 he01 (by native_decide)
  have hq10_02 : q10.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent02 he10 he02 (by native_decide)
  have hq10_10 : q10.1.coeff (boundedExponentFinsupp cubicExponent10) = 1 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_self cubicExponent10 he10
  have hq10_11 : q10.1.coeff (boundedExponentFinsupp cubicExponent11) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent11 he10 he11 (by native_decide)
  have hq10_20 : q10.1.coeff (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q10] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent10 cubicExponent20 he10 he20 (by native_decide)
  have hq11_00 : q11.1.coeff (boundedExponentFinsupp cubicExponent00) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent00 he11 he00 (by native_decide)
  have hq11_01 : q11.1.coeff (boundedExponentFinsupp cubicExponent01) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent01 he11 he01 (by native_decide)
  have hq11_02 : q11.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent02 he11 he02 (by native_decide)
  have hq11_10 : q11.1.coeff (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent10 he11 he10 (by native_decide)
  have hq11_11 : q11.1.coeff (boundedExponentFinsupp cubicExponent11) = 1 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_self cubicExponent11 he11
  have hq11_20 : q11.1.coeff (boundedExponentFinsupp cubicExponent20) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent11 cubicExponent20 he11 he20 (by native_decide)
  have hq20_00 : q20.1.coeff (boundedExponentFinsupp cubicExponent00) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent00 he20 he00 (by native_decide)
  have hq20_01 : q20.1.coeff (boundedExponentFinsupp cubicExponent01) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent01 he20 he01 (by native_decide)
  have hq20_02 : q20.1.coeff (boundedExponentFinsupp cubicExponent02) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent02 he20 he02 (by native_decide)
  have hq20_03 : q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
    exact (D.homogenizing_cross_coefficients hshape hcard).2
  have hq20_10 : q20.1.coeff (boundedExponentFinsupp cubicExponent10) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent10 he20 he10 (by native_decide)
  have hq20_11 : q20.1.coeff (boundedExponentFinsupp cubicExponent11) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_ne
      cubicExponent20 cubicExponent11 he20 he11 (by native_decide)
  have hq20_12 : q20.1.coeff (boundedExponentFinsupp cubicExponent12) = c := rfl
  have hq20_20 : q20.1.coeff (boundedExponentFinsupp cubicExponent20) = 1 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_self cubicExponent20 he20
  have hq20_21 : q20.1.coeff (boundedExponentFinsupp cubicExponent21) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent20 cubicExponent21 he20
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have hq20_30 : q20.1.coeff (boundedExponentFinsupp cubicExponent30) = 0 := by
    simpa [q20] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent20 cubicExponent30 he20
        (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  let F : Form 4 :=
    formMul q20 homogenizingLinearForm -
      formMul q10 (variableLinearForm 0) -
        c • formMul q11 (variableLinearForm 1)
  have hFP : F ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)) := by
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent20 he20)).2 (by simp)
      · exact formMul_mem_submoduleProduct
          (D.basis (D.basisIndexOfExponent cubicExponent10 he10)).2 (by simp)
    · exact Submodule.smul_mem _ c (formMul_mem_submoduleProduct
        (D.basis (D.basisIndexOfExponent cubicExponent11 he11)).2 (by simp))
  have hFcoeff : ∀ e : CubicExponent,
      F.1.coeff (boundedExponentFinsupp e) = 0 := by
    intro e
    rcases cubicExponent_cases e with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [F, Submodule.coe_sub, Submodule.coe_smul,
        MvPolynomial.coeff_sub, MvPolynomial.coeff_smul]
    · rw [coeff_formMul_homogenizing, hq20_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · rw [coeff_formMul_homogenizing, hq20_01,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent01
          cubicExponent00 1 (by intro i; fin_cases i <;> decide), hq11_00]
      simp
    · rw [coeff_formMul_homogenizing, hq20_02,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent02
          cubicExponent01 1 (by intro i; fin_cases i <;> decide), hq11_01]
      simp
    · rw [coeff_formMul_homogenizing, hq20_03,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
          (by rw [boundedExponentFinsupp_apply]; decide),
        coeff_formMul_variable_at_bounded q11 cubicExponent03
          cubicExponent02 1 (by intro i; fin_cases i <;> decide), hq11_02]
      simp
    · rw [coeff_formMul_homogenizing, hq20_10,
        coeff_formMul_variable_at_bounded q10 cubicExponent10
          cubicExponent00 0 (by intro i; fin_cases i <;> decide), hq10_00,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · rw [coeff_formMul_homogenizing, hq20_11,
        coeff_formMul_variable_at_bounded q10 cubicExponent11
          cubicExponent01 0 (by intro i; fin_cases i <;> decide), hq10_01,
        coeff_formMul_variable_at_bounded q11 cubicExponent11
          cubicExponent10 1 (by intro i; fin_cases i <;> decide), hq11_10]
      simp
    · rw [coeff_formMul_homogenizing, hq20_12,
        coeff_formMul_variable_at_bounded q10 cubicExponent12
          cubicExponent02 0 (by intro i; fin_cases i <;> decide), hq10_02,
        coeff_formMul_variable_at_bounded q11 cubicExponent12
          cubicExponent11 1 (by intro i; fin_cases i <;> decide), hq11_11]
      simp [smul_eq_mul]
    · rw [coeff_formMul_homogenizing, hq20_20,
        coeff_formMul_variable_at_bounded q10 cubicExponent20
          cubicExponent10 0 (by intro i; fin_cases i <;> decide), hq10_10,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
    · rw [coeff_formMul_homogenizing, hq20_21,
        coeff_formMul_variable_at_bounded q10 cubicExponent21
          cubicExponent11 0 (by intro i; fin_cases i <;> decide), hq10_11,
        coeff_formMul_variable_at_bounded q11 cubicExponent21
          cubicExponent20 1 (by intro i; fin_cases i <;> decide), hq11_20]
      simp
    · rw [coeff_formMul_homogenizing, hq20_30,
        coeff_formMul_variable_at_bounded q10 cubicExponent30
          cubicExponent20 0 (by intro i; fin_cases i <;> decide), hq10_20,
        coeff_formMul_variable_eq_zero_of_coordinate_zero q11 1 _
          (by rw [boundedExponentFinsupp_apply]; decide)]
      simp
  have hFzero := D.eq_zero_of_homogenizing_bounded_coeff_zero
    hshape hcard hFP hFcoeff
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hFzero
  simpa [add_comm] using hFzero

/-- The two overlap relations kill every possible degree-three tail in the
three non-monomial reduced basis elements of the hidden-coordinate shape. -/
theorem ReducedCubicShadowData.homogenizing_tail_coefficients_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    let he10 : cubicExponent10 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent10_mem_homogenizingTriangle
    let he11 : cubicExponent11 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent11_mem_homogenizingTriangle
    let he20 : cubicExponent20 ∈ D.exponentSet := by
      rw [hshape]
      exact cubicExponent20_mem_homogenizingTriangle
    let q10 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
    let q11 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
    let q20 : Form 3 :=
      ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
    q10.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q11.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent12) = 0 ∧
      q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 := by
  classical
  dsimp only
  have he10 : cubicExponent10 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent10_mem_homogenizingTriangle
  have he11 : cubicExponent11 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent11_mem_homogenizingTriangle
  have he20 : cubicExponent20 ∈ D.exponentSet := by
    rw [hshape]
    exact cubicExponent20_mem_homogenizingTriangle
  let q10 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent10 he10)).1 : Form 3)
  let q11 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent11 he11)).1 : Form 3)
  let q20 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent20 he20)).1 : Form 3)
  let a : ℝ := q10.1.coeff (boundedExponentFinsupp cubicExponent03)
  let b : ℝ := q11.1.coeff (boundedExponentFinsupp cubicExponent03)
  let c : ℝ := q20.1.coeff (boundedExponentFinsupp cubicExponent12)
  have hcross := D.homogenizing_cross_coefficients hshape hcard
  have hbc : b = c := hcross.1
  have hd : q20.1.coeff (boundedExponentFinsupp cubicExponent03) = 0 :=
    hcross.2
  have hsquare : formMul q20 homogenizingLinearForm =
      formMul q10 (variableLinearForm 0) +
        c • formMul q11 (variableLinearForm 1) := by
    simpa [q10, q11, q20, c] using
      D.homogenizing_square_relation hshape hcard
  have hq11_12 : q11.1.coeff (boundedExponentFinsupp cubicExponent12) = 0 := by
    simpa [q11] using D.coeff_basisIndexOfExponent_of_lt
      cubicExponent11 cubicExponent12 he11
        (boundedExponentFinsupp_lex_lt_of_second _ _ (by decide) (by decide))
  have ha : a = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
        f.1.coeff (boundedExponentFinsupp quarticExponent13)) hsquare
    change (formMul q20 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent13) =
      (formMul q10 (variableLinearForm 0) +
        c • formMul q11 (variableLinearForm 1)).1.coeff
          (boundedExponentFinsupp quarticExponent13) at hcoeff
    simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul] at hcoeff
    rw [coeff_formMul_homogenizing,
      form_coeff_eq_zero_of_visibleDegree_gt q20 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_at_bounded q10 quarticExponent13
        cubicExponent03 0 (by intro i; fin_cases i <;> decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent13
        cubicExponent12 1 (by intro i; fin_cases i <;> decide), hq11_12] at hcoeff
    simpa [a] using hcoeff.symm
  have hcb : c * b = 0 := by
    have hcoeff := congrArg (fun f : Form 4 ↦
        f.1.coeff (boundedExponentFinsupp quarticExponent04)) hsquare
    change (formMul q20 homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp quarticExponent04) =
      (formMul q10 (variableLinearForm 0) +
        c • formMul q11 (variableLinearForm 1)).1.coeff
          (boundedExponentFinsupp quarticExponent04) at hcoeff
    simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul] at hcoeff
    rw [coeff_formMul_homogenizing,
      form_coeff_eq_zero_of_visibleDegree_gt q20 _
        (by rw [boundedExponentFinsupp_sum]; decide),
      coeff_formMul_variable_eq_zero_of_coordinate_zero q10 0 _
        (by rw [boundedExponentFinsupp_apply]; decide),
      coeff_formMul_variable_at_bounded q11 quarticExponent04
        cubicExponent03 1 (by intro i; fin_cases i <;> decide)] at hcoeff
    simpa [b] using hcoeff.symm
  have hb : b = 0 := by
    have hbb : b * b = 0 := by simpa [hbc] using hcb
    exact mul_self_eq_zero.mp hbb
  have hc : c = 0 := hbc.symm.trans hb
  exact ⟨ha, hb, hc, hd⟩

/-- Every reduced cubic basis vector in the hidden-coordinate equality
shape has visible degree at most two. -/
theorem ReducedCubicShadowData.homogenizing_basis_totalDegree_le_two
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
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
  have heTriangle : e ∈ cubicExponentHomogenizingTriangle := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  have htail := D.homogenizing_tail_coefficients_zero hshape hcard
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
  rcases cubicExponent_mem_homogenizingTriangle_cases e heTriangle with
    rfl | rfl | rfl | rfl | rfl | rfl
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

end TernarySextic
