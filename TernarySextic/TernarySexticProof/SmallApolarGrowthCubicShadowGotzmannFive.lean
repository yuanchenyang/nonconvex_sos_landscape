import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmann

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

noncomputable section

namespace TernarySextic

/-! Exact finite shapes in the five-dimensional minimal cubic-shadow case. -/

def cubicExponentHomogenizingTriangleErase00 : Finset CubicExponent :=
  cubicExponentHomogenizingTriangle.erase cubicExponent00

def cubicExponentHomogenizingTriangleErase02 : Finset CubicExponent :=
  cubicExponentHomogenizingTriangle.erase cubicExponent02

def cubicExponentHomogenizingTriangleErase20 : Finset CubicExponent :=
  cubicExponentHomogenizingTriangle.erase cubicExponent20

def cubicExponentFirstVariableTriangleErase10 : Finset CubicExponent :=
  cubicExponentFirstVariableTriangle.erase cubicExponent10

def cubicExponentFirstVariableTriangleErase12 : Finset CubicExponent :=
  cubicExponentFirstVariableTriangle.erase cubicExponent12

def cubicExponentFirstVariableTriangleErase30 : Finset CubicExponent :=
  cubicExponentFirstVariableTriangle.erase cubicExponent30

def cubicExponentSecondVariableTriangleErase01 : Finset CubicExponent :=
  cubicExponentSecondVariableTriangle.erase cubicExponent01

def cubicExponentSecondVariableTriangleErase03 : Finset CubicExponent :=
  cubicExponentSecondVariableTriangle.erase cubicExponent03

def cubicExponentSecondVariableTriangleErase21 : Finset CubicExponent :=
  cubicExponentSecondVariableTriangle.erase cubicExponent21

private abbrev cubicExponentCoordinateTriangleEraseShapes :
    Finset (Finset CubicExponent) :=
  {cubicExponentHomogenizingTriangleErase00,
    cubicExponentHomogenizingTriangleErase02,
    cubicExponentHomogenizingTriangleErase20,
    cubicExponentFirstVariableTriangleErase10,
    cubicExponentFirstVariableTriangleErase12,
    cubicExponentFirstVariableTriangleErase30,
    cubicExponentSecondVariableTriangleErase01,
    cubicExponentSecondVariableTriangleErase03,
    cubicExponentSecondVariableTriangleErase21}

/-- There are exactly nine five-pivot cubic sets with the minimal
nine-element linear shadow. -/
theorem cubicExponentSet_eq_coordinateTriangleErase_of_card_five_shadow_nine :
    ∀ S : Finset CubicExponent,
      S.card = 5 → (cubicExponentShadow S).card = 9 →
        S = cubicExponentHomogenizingTriangleErase00 ∨
          S = cubicExponentHomogenizingTriangleErase02 ∨
          S = cubicExponentHomogenizingTriangleErase20 ∨
          S = cubicExponentFirstVariableTriangleErase10 ∨
          S = cubicExponentFirstVariableTriangleErase12 ∨
          S = cubicExponentFirstVariableTriangleErase30 ∨
          S = cubicExponentSecondVariableTriangleErase01 ∨
          S = cubicExponentSecondVariableTriangleErase03 ∨
          S = cubicExponentSecondVariableTriangleErase21 := by
  have hmem : ∀ S : Finset CubicExponent,
      S.card = 5 → (cubicExponentShadow S).card = 9 →
        S ∈ cubicExponentCoordinateTriangleEraseShapes := by
    decide
  intro S hS hshadow
  simpa [cubicExponentCoordinateTriangleEraseShapes] using
    hmem S hS hshadow

/-- A five-dimensional cubic subspace with nine-dimensional linear shadow
admits reduced data in one of the nine exact finite equality shapes. -/
theorem exists_reducedCubicShadowData_coordinateTriangleErase_of_five
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 5)
    (hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 9) :
    ∃ D : ReducedCubicShadowData Q,
      D.exponentSet = cubicExponentHomogenizingTriangleErase00 ∨
        D.exponentSet = cubicExponentHomogenizingTriangleErase02 ∨
        D.exponentSet = cubicExponentHomogenizingTriangleErase20 ∨
        D.exponentSet = cubicExponentFirstVariableTriangleErase10 ∨
        D.exponentSet = cubicExponentFirstVariableTriangleErase12 ∨
        D.exponentSet = cubicExponentFirstVariableTriangleErase30 ∨
        D.exponentSet = cubicExponentSecondVariableTriangleErase01 ∨
        D.exponentSet = cubicExponentSecondVariableTriangleErase03 ∨
        D.exponentSet = cubicExponentSecondVariableTriangleErase21 := by
  let D := Classical.choice (exists_reducedCubicShadowData Q)
  have hEcard : D.exponentSet.card = 5 :=
    D.exponentSet_card.trans hQ
  have hshadowLower : 9 ≤ (cubicExponentShadow D.exponentSet).card :=
    cubicExponentShadow_card_ge_nine_of_card_five D.exponentSet hEcard
  have hshadowUpper : (cubicExponentShadow D.exponentSet).card ≤ 9 := by
    exact D.shadow_le_product.trans_eq hprod
  have hshadowEq : (cubicExponentShadow D.exponentSet).card = 9 := by
    omega
  exact ⟨D,
    cubicExponentSet_eq_coordinateTriangleErase_of_card_five_shadow_nine
      D.exponentSet hEcard hshadowEq⟩

theorem cubicExponentShadow_mono {S T : Finset CubicExponent}
    (hST : S ⊆ T) : cubicExponentShadow S ⊆ cubicExponentShadow T := by
  simp only [cubicExponentShadow]
  exact Finset.union_subset_union
    (Finset.union_subset_union (Finset.image_mono _ hST)
      (Finset.image_mono _ hST))
    (Finset.image_mono _ hST)

/-- Coordinate projection remains injective when the leading set is any
subset of the first-coordinate triangle. -/
theorem ReducedCubicShadowData.eq_zero_of_firstVariable_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ s : Fin 2 →₀ ℕ, s 0 ≠ 0 → f.1.coeff s = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  have hleadFull := cubicExponentShadow_mono hsubset hleadmem
  rw [cubicExponentShadow_firstVariableTriangle] at hleadFull
  have hx : 1 ≤ ((formLeadingExponent f hf).1 0).val := by
    simpa [quarticExponentFirstVariableTetrahedron] using hleadFull
  have hx' : (MonomialOrder.lex.degree f.1) 0 ≠ 0 := by
    have hval := formLeadingExponent_val f hf 0
    omega
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff : f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hx')

/-- The analogous projection statement for a subset of the second-coordinate
triangle. -/
theorem ReducedCubicShadowData.eq_zero_of_secondVariable_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ s : Fin 2 →₀ ℕ, s 1 ≠ 0 → f.1.coeff s = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  have hleadFull := cubicExponentShadow_mono hsubset hleadmem
  rw [cubicExponentShadow_secondVariableTriangle] at hleadFull
  have hy : 1 ≤ ((formLeadingExponent f hf).1 1).val := by
    simpa [quarticExponentSecondVariableTetrahedron] using hleadFull
  have hy' : (MonomialOrder.lex.degree f.1) 1 ≠ 0 := by
    have hval := formLeadingExponent_val f hf 1
    omega
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff : f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hy')

/-- The hidden-coordinate projection statement likewise only needs
containment in the hidden-coordinate triangle. -/
theorem ReducedCubicShadowData.eq_zero_of_homogenizing_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ s : Fin 2 →₀ ℕ,
      s 0 + s 1 ≤ 3 → f.1.coeff s = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  have hleadFull := cubicExponentShadow_mono hsubset hleadmem
  rw [cubicExponentShadow_homogenizingTriangle] at hleadFull
  have hsum : ((formLeadingExponent f hf).1 0).val +
      ((formLeadingExponent f hf).1 1).val ≤ 3 := by
    simpa [quarticExponentHomogenizingTetrahedron] using hleadFull
  have hzero := formLeadingExponent_val f hf 0
  have hone := formLeadingExponent_val f hf 1
  have hdegreeSum : (MonomialOrder.lex.degree f.1) 0 +
      (MonomialOrder.lex.degree f.1) 1 ≤ 3 := by
    omega
  have hfval : f.1 ≠ 0 := by
    intro hpoly
    exact hf (Subtype.ext hpoly)
  have hleadCoeff : f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hdegreeSum)

theorem ReducedCubicShadowData.eq_zero_of_firstVariable_bounded_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentFirstVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent, (e.1 0).val ≠ 0 →
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_firstVariable_coeff_zero_of_subset hsubset hcard hfP
  intro s hs
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 4
  · rw [← boundedExponentFinsupp_ofFinsupp 4 s hsLe]
    apply hcoeff
    simpa [boundedExponentPairOfFinsupp] using hs
  · exact form_coeff_eq_zero_of_visibleDegree_gt f s (by omega)

theorem ReducedCubicShadowData.eq_zero_of_secondVariable_bounded_coeff_zero_of_subset
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hsubset : D.exponentSet ⊆ cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : QuarticExponent, (e.1 1).val ≠ 0 →
      f.1.coeff (boundedExponentFinsupp e) = 0) :
    f = 0 := by
  apply D.eq_zero_of_secondVariable_coeff_zero_of_subset hsubset hcard hfP
  intro s hs
  by_cases hsLe : s.sum (fun _ n ↦ n) ≤ 4
  · rw [← boundedExponentFinsupp_ofFinsupp 4 s hsLe]
    apply hcoeff
    simpa [boundedExponentPairOfFinsupp] using hs
  · exact form_coeff_eq_zero_of_visibleDegree_gt f s (by omega)

end TernarySextic
