import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannSecond

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Common-factor extraction for the second-visible-coordinate triangle. -/

/-- A six-dimensional second-coordinate minimal shadow has a genuine common
linear factor. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_secondVariable
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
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
  have he21 : cubicExponent21 ∈ D.exponentSet := by rw [hshape]; native_decide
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
  let q21 : Form 3 :=
    ((D.basis (D.basisIndexOfExponent cubicExponent21 he21)).1 : Form 3)
  have hq01deg : q01.1.totalDegree ≤ 1 := by
    simpa [q01] using D.secondVariable_q01_totalDegree_le_one hshape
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
  let x2 : Form 2 := formMul x x
  have h02zero : formMul q02 z - formMul q01 y +
      a • formMul q01 z = 0 := by
    simpa [q01, q02, z, y, a] using
      D.secondVariable_q02_relation hshape hcard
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
      D.secondVariable_q03_relation hshape hcard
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
      D.secondVariable_q11_relation hshape hcard
  have h12 : formMul q12 z = formMul q02 x := by
    simpa [q02, q12, z, x] using
      D.secondVariable_q12_relation hshape hcard
  have h21 : formMul q21 z = formMul q11 x := by
    simpa [q11, q21, z, x] using
      D.secondVariable_q21_relation hshape hcard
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
  have hf21 : q21 = formMul ell x2 := by
    have hv21 := congrArg Subtype.val h21
    have hv11 := congrArg Subtype.val hf11
    apply Subtype.ext
    simp [ell, x2, xz, z, x, formMul, homogenizingLinearForm,
      variableLinearForm] at hv21 hv11 ⊢
    rw [hv21, hv11]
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
  have heTriangle : e ∈ cubicExponentSecondVariableTriangle := by
    rw [← hshape]
    exact he
  have hindex : D.basisIndexOfExponent e he = i :=
    D.basisIndexOfExponent_eq_of_total e he i heDef
  rcases cubicExponent_mem_secondVariableTriangle_cases e heTriangle with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hi' : D.basisIndexOfExponent _ _ = i := hindex
    rw [← hi']
  · exact ⟨z2, hf01⟩
  · exact ⟨p02z, hf02⟩
  · exact ⟨p03, hf03⟩
  · exact ⟨xz, hf11⟩
  · exact ⟨p02x, hf12⟩
  · exact ⟨x2, hf21⟩

end TernarySextic
