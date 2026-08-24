import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowReducedBasis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! A reduced cubic basis whose leading exponent set is the same finite set
used in the Macaulay shadow count.  This is the common input to the two
coefficient-level Gotzmann equality calculations. -/

/-- A harmless value used to make leading exponent a total function. -/
def zeroCubicExponent : CubicExponent :=
  ⟨fun _ ↦ 0, by simp⟩

/-- The leading exponent of a cubic, with an arbitrary value at zero. -/
def cubicLeadingExponentTotal (f : Form 3) : CubicExponent :=
  if h : f ≠ 0 then cubicLeadingExponent f h else zeroCubicExponent

@[simp] theorem cubicLeadingExponentTotal_eq
    (f : Form 3) (hf : f ≠ 0) :
    cubicLeadingExponentTotal f = cubicLeadingExponent f hf := by
  simp only [cubicLeadingExponentTotal, dif_pos hf]

/-- All data retained from simultaneously row-reducing a cubic subspace and
performing its leading-monomial shadow count. -/
structure ReducedCubicShadowData (Q : Submodule ℝ (Form 3)) where
  index : Finset Q
  basis : index → Q
  index_card : index.card = Module.finrank ℝ Q
  basis_ne : ∀ i, ((basis i).1 : Form 3) ≠ 0
  leading_injective : Function.Injective
    (fun i ↦ MonomialOrder.lex.degree ((basis i).1 : Form 3).1)
  reduced : ∀ i j,
    ((basis i).1 : Form 3).1.coeff
        (MonomialOrder.lex.degree ((basis j).1 : Form 3).1) =
      (Pi.single i (1 : ℝ) : index → ℝ) j
  basis_linearIndependent : LinearIndependent ℝ basis
  exponentSet : Finset CubicExponent
  exponentSet_eq : exponentSet = Finset.univ.image
    (fun i ↦ cubicLeadingExponentTotal ((basis i).1 : Form 3))
  exponentSet_card : exponentSet.card = Module.finrank ℝ Q
  productBasis : (cubicExponentShadow exponentSet) → Form 4
  productBasis_ne : ∀ t, productBasis t ≠ 0
  productBasis_mem : ∀ t,
    productBasis t ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1))
  productBasis_leading : ∀ t,
    formLeadingExponent (productBasis t) (productBasis_ne t) = t.1
  productBasis_linearIndependent : LinearIndependent ℝ productBasis
  shadow_le_product : (cubicExponentShadow exponentSet).card ≤
    Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))

/-- A fixed nonzero echelon family supplies one independent product for each
exponent in its monomial shadow. -/
theorem exists_cubicExponentSet_shadow_le_product_of_echelon_family
    (Q : Submodule ℝ (Form 3))
    {ι : Type*} [Fintype ι]
    (r : ι → Q)
    (hrne : ∀ i, ((r i).1 : Form 3) ≠ 0)
    (hrdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree ((r i).1 : Form 3).1)) :
    ∃ (E : Finset CubicExponent)
        (f : (cubicExponentShadow E) → Form 4),
      E = Finset.univ.image
        (fun i ↦ cubicLeadingExponentTotal ((r i).1 : Form 3)) ∧
      E.card = Fintype.card ι ∧
      (∀ t, f t ≠ 0) ∧
      (∀ t, f t ∈
        submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) ∧
      (∀ t (ht : f t ≠ 0),
        formLeadingExponent (f t) ht = t.1) ∧
      LinearIndependent ℝ f ∧
      (cubicExponentShadow E).card ≤
        Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  classical
  let lead : ι → CubicExponent := fun i ↦
    cubicLeadingExponentTotal ((r i).1 : Form 3)
  let E : Finset CubicExponent := Finset.univ.image lead
  have hleadActual : ∀ i,
      lead i = cubicLeadingExponent ((r i).1 : Form 3) (hrne i) := by
    intro i
    exact cubicLeadingExponentTotal_eq ((r i).1 : Form 3) (hrne i)
  have hleadInjective : Function.Injective lead := by
    intro i j hij
    rw [hleadActual i, hleadActual j] at hij
    apply hrdegree
    apply Finsupp.ext
    intro k
    have hk := congrArg (fun s : CubicExponent ↦ (s.1 k).val) hij
    simpa [cubicLeadingExponent_val] using hk
  have hEcard : E.card = Fintype.card ι := by
    dsimp only [E]
    exact Finset.card_image_of_injective Finset.univ hleadInjective
  let P := submoduleProduct Q (⊤ : Submodule ℝ (Form 1))
  have hshadowWitness :
      ∀ t : (cubicExponentShadow E),
        ∃ (f : Form 4) (hf : f ≠ 0),
          f ∈ P ∧ formLeadingExponent f hf = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hzx | hy
    · rcases Finset.mem_union.mp hzx with hz | hx
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hz
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hsE
        let f : Form 4 := formMul ((r i).1 : Form 3) homogenizingLinearForm
        let hf : f ≠ 0 := formMul_homogenizing_ne_zero (hrne i)
        refine ⟨f, hf, ?_, ?_⟩
        · exact formMul_mem_submoduleProduct (r i).2 (by simp)
        · calc
            formLeadingExponent f hf =
                cubicExponentHomogenizingSuccessor
                  (cubicLeadingExponent ((r i).1 : Form 3) (hrne i)) := by
              simpa [f] using cubicLeadingExponent_formMul_homogenizing
                ((r i).1 : Form 3) (hrne i)
            _ = cubicExponentHomogenizingSuccessor s := by
              apply congrArg cubicExponentHomogenizingSuccessor
              exact (hleadActual i).symm.trans his
            _ = t.1 := hst
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hsE
        let f : Form 4 := formMul ((r i).1 : Form 3) (variableLinearForm 0)
        let hf : f ≠ 0 := formMul_variable_ne_zero (hrne i) 0
        refine ⟨f, hf, ?_, ?_⟩
        · exact formMul_mem_submoduleProduct (r i).2 (by simp)
        · calc
            formLeadingExponent f hf =
                cubicExponentVariableSuccessor
                  (cubicLeadingExponent ((r i).1 : Form 3) (hrne i)) 0 := by
              simpa [f] using cubicLeadingExponent_formMul_variable
                ((r i).1 : Form 3) (hrne i) 0
            _ = cubicExponentVariableSuccessor s 0 := by
              apply congrArg (fun a ↦ cubicExponentVariableSuccessor a 0)
              exact (hleadActual i).symm.trans his
            _ = t.1 := hst
    · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hsE
      let f : Form 4 := formMul ((r i).1 : Form 3) (variableLinearForm 1)
      let hf : f ≠ 0 := formMul_variable_ne_zero (hrne i) 1
      refine ⟨f, hf, ?_, ?_⟩
      · exact formMul_mem_submoduleProduct (r i).2 (by simp)
      · calc
          formLeadingExponent f hf =
              cubicExponentVariableSuccessor
                (cubicLeadingExponent ((r i).1 : Form 3) (hrne i)) 1 := by
            simpa [f] using cubicLeadingExponent_formMul_variable
              ((r i).1 : Form 3) (hrne i) 1
          _ = cubicExponentVariableSuccessor s 1 := by
            apply congrArg (fun a ↦ cubicExponentVariableSuccessor a 1)
            exact (hleadActual i).symm.trans his
          _ = t.1 := hst
  choose f hf hmem hleading using hshadowWitness
  have hdegreeInjective : Function.Injective
      (fun t : (cubicExponentShadow E) ↦
        MonomialOrder.lex.degree (f t).1) := by
    intro a b hab
    apply Subtype.ext
    rw [← hleading a, ← hleading b]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hab
  have hLI : LinearIndependent ℝ f :=
    linearIndependent_forms_of_injective_lexDegree
      f hf hdegreeInjective
  have hleadingAll : ∀ t (ht : f t ≠ 0),
      formLeadingExponent (f t) ht = t.1 := by
    intro t _ht
    exact hleading t
  let g : (cubicExponentShadow E) → P :=
    fun t ↦ ⟨f t, hmem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  have hcardLe : Fintype.card (cubicExponentShadow E) ≤
      Module.finrank ℝ P := by
    calc
      Fintype.card (cubicExponentShadow E) =
          Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
        (finrank_span_eq_card hLIg).symm
      _ ≤ Module.finrank ℝ P :=
        (Submodule.span ℝ (Set.range g)).finrank_le
  refine ⟨E, f, rfl, hEcard, hf, hmem, hleadingAll, hLI, ?_⟩
  simpa [P] using hcardLe

/-- Every cubic subspace admits reduced shadow data. -/
theorem exists_reducedCubicShadowData
    (Q : Submodule ℝ (Form 3)) :
    Nonempty (ReducedCubicShadowData Q) := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree Q
  obtain ⟨r, hrneQ, hrdegree, hrcoeff, hrLI⟩ :=
    exists_reduced_cubic_family_of_echelon_finset
      Q S hScard hSne hSdegree
  have hrne : ∀ i, ((r i).1 : Form 3) ≠ 0 := by
    intro i hzero
    exact hrneQ i (Subtype.ext hzero)
  have hrdegreeInj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree ((r i).1 : Form 3).1) := by
    intro i j hij
    apply Subtype.ext
    apply hSdegree i.2 j.2
    exact (hrdegree i).symm.trans (hij.trans (hrdegree j))
  obtain ⟨E, f, hEeq, hEcard, hf, hmem, hleading, hLI, hshadow⟩ :=
    exists_cubicExponentSet_shadow_le_product_of_echelon_family
      Q r hrne hrdegreeInj
  have hEcardQ : E.card = Module.finrank ℝ Q := by
    rw [hEcard]
    simpa using hScard
  refine ⟨{
    index := S
    basis := r
    index_card := hScard
    basis_ne := hrne
    leading_injective := hrdegreeInj
    reduced := ?_
    basis_linearIndependent := hrLI
    exponentSet := E
    exponentSet_eq := hEeq
    exponentSet_card := hEcardQ
    productBasis := f
    productBasis_ne := hf
    productBasis_mem := hmem
    productBasis_leading := fun t ↦ hleading t (hf t)
    productBasis_linearIndependent := hLI
    shadow_le_product := hshadow
  }⟩
  intro i j
  rw [hrdegree j]
  exact hrcoeff i j

/-- At equality in the shadow bound, the selected shadow products span the
entire cubic-linear product space. -/
theorem ReducedCubicShadowData.productBasis_span_eq_top
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    Submodule.span ℝ (Set.range (fun t ↦
      (⟨D.productBasis t, D.productBasis_mem t⟩ :
        submoduleProduct Q (⊤ : Submodule ℝ (Form 1))))) = ⊤ := by
  let P := submoduleProduct Q (⊤ : Submodule ℝ (Form 1))
  let g : (cubicExponentShadow D.exponentSet) → P := fun t ↦
    ⟨D.productBasis t, D.productBasis_mem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using D.productBasis_linearIndependent
  have hcard' : Fintype.card (cubicExponentShadow D.exponentSet) =
      Module.finrank ℝ P := by
    simpa [P] using hcard.symm
  exact LinearIndependent.span_eq_top_of_card_eq_finrank'
    (K := ℝ) (V := P) (ι := cubicExponentShadow D.exponentSet) (b := g)
    hLIg hcard'

/-- Consequently the leading exponent of every nonzero element of the
minimal product space belongs to the finite monomial shadow. -/
theorem ReducedCubicShadowData.leading_mem_shadow_of_mem_product
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4} (hf : f ≠ 0)
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) :
    formLeadingExponent f hf ∈ cubicExponentShadow D.exponentSet := by
  classical
  let P := submoduleProduct Q (⊤ : Submodule ℝ (Form 1))
  let g : (cubicExponentShadow D.exponentSet) → P := fun t ↦
    ⟨D.productBasis t, D.productBasis_mem t⟩
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ := by
    exact D.productBasis_span_eq_top hcard
  let z : P := ⟨f, hfP⟩
  have hzmem : z ∈ Submodule.span ℝ (Set.range g) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hzmem
  have hcne : ∃ i, c i ≠ 0 := by
    by_contra hall
    have hczero : c = 0 := by
      funext i
      by_contra hi
      exact hall ⟨i, hi⟩
    have hzero := congrArg P.subtype hc
    rw [hczero] at hzero
    simp [g, z] at hzero
    exact hf hzero.symm
  have hactive :
      (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := hcne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hdegreeInjective : Function.Injective
      (fun t : (cubicExponentShadow D.exponentSet) ↦
        MonomialOrder.lex.degree (D.productBasis t).1) := by
    intro a b hab
    apply Subtype.ext
    rw [← D.productBasis_leading a, ← D.productBasis_leading b]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hab
  obtain ⟨j, _hcj, hjdegree⟩ :=
    exists_lexDegree_sum_eq_of_active
      D.productBasis D.productBasis_ne hdegreeInjective c hactive
  have hsum : ∑ i, c i • D.productBasis i = f := by
    have hval := congrArg P.subtype hc
    simpa [g, z] using hval
  rw [hsum] at hjdegree
  have hleading : formLeadingExponent f hf = j.1 := by
    rw [← D.productBasis_leading j]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hjdegree
  rw [hleading]
  exact j.2

/-- Quartic exponents divisible by the hidden homogeneous coordinate. -/
def quarticExponentHomogenizingTetrahedron : Finset QuarticExponent :=
  Finset.univ.filter fun s ↦ (s.1 0).val + (s.1 1).val ≤ 3

/-- Quartic exponents divisible by the first visible coordinate. -/
def quarticExponentFirstVariableTetrahedron : Finset QuarticExponent :=
  Finset.univ.filter fun s ↦ 1 ≤ (s.1 0).val

/-- Quartic exponents divisible by the second visible coordinate. -/
def quarticExponentSecondVariableTetrahedron : Finset QuarticExponent :=
  Finset.univ.filter fun s ↦ 1 ≤ (s.1 1).val

theorem cubicExponentShadow_homogenizingTriangle :
    cubicExponentShadow cubicExponentHomogenizingTriangle =
      quarticExponentHomogenizingTetrahedron := by
  decide

theorem cubicExponentShadow_firstVariableTriangle :
    cubicExponentShadow cubicExponentFirstVariableTriangle =
      quarticExponentFirstVariableTetrahedron := by
  decide

theorem cubicExponentShadow_secondVariableTriangle :
    cubicExponentShadow cubicExponentSecondVariableTriangle =
      quarticExponentSecondVariableTetrahedron := by
  decide

/-- In the first-coordinate equality shape, the coefficients divisible by
the first variable determine an element of the product space. -/
theorem ReducedCubicShadowData.eq_zero_of_firstVariable_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentFirstVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ s : Fin 2 →₀ ℕ, s 0 ≠ 0 → f.1.coeff s = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  rw [hshape, cubicExponentShadow_firstVariableTriangle] at hleadmem
  have hx : 1 ≤ ((formLeadingExponent f hf).1 0).val := by
    simpa [quarticExponentFirstVariableTetrahedron] using hleadmem
  have hx' : (MonomialOrder.lex.degree f.1) 0 ≠ 0 := by
    have hval := formLeadingExponent_val f hf 0
    omega
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff :
      f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hx')

/-- The analogous injectivity statement in the second-coordinate shape. -/
theorem ReducedCubicShadowData.eq_zero_of_secondVariable_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentSecondVariableTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card)
    {f : Form 4}
    (hfP : f ∈ submoduleProduct Q (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ s : Fin 2 →₀ ℕ, s 1 ≠ 0 → f.1.coeff s = 0) :
    f = 0 := by
  by_contra hf
  have hleadmem := D.leading_mem_shadow_of_mem_product hcard hf hfP
  rw [hshape, cubicExponentShadow_secondVariableTriangle] at hleadmem
  have hy : 1 ≤ ((formLeadingExponent f hf).1 1).val := by
    simpa [quarticExponentSecondVariableTetrahedron] using hleadmem
  have hy' : (MonomialOrder.lex.degree f.1) 1 ≠ 0 := by
    have hval := formLeadingExponent_val f hf 1
    omega
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hleadCoeff :
      f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hy')

/-- In the hidden-coordinate equality shape, restriction to affine monomials
of total visible degree at most three is injective on the product space. -/
theorem ReducedCubicShadowData.eq_zero_of_homogenizing_coeff_zero
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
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
  rw [hshape, cubicExponentShadow_homogenizingTriangle] at hleadmem
  have hsum : ((formLeadingExponent f hf).1 0).val +
      ((formLeadingExponent f hf).1 1).val ≤ 3 := by
    simpa [quarticExponentHomogenizingTetrahedron] using hleadmem
  have hzero := formLeadingExponent_val f hf 0
  have hone := formLeadingExponent_val f hf 1
  have hdegreeSum : (MonomialOrder.lex.degree f.1) 0 +
      (MonomialOrder.lex.degree f.1) 1 ≤ 3 := by
    omega
  have hfval : f.1 ≠ 0 := by
    intro hpoly
    exact hf (Subtype.ext hpoly)
  have hleadCoeff :
      f.1.coeff (MonomialOrder.lex.degree f.1) ≠ 0 :=
    MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hfval
  exact hleadCoeff (hcoeff _ hdegreeSum)

/-- In the six-dimensional equality case, the reduced leading set is one
of the three full coordinate triangles. -/
theorem exists_reducedCubicShadowData_coordinateTriangle_of_six
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 6)
    (hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 10) :
    ∃ D : ReducedCubicShadowData Q,
      D.exponentSet = cubicExponentHomogenizingTriangle ∨
        D.exponentSet = cubicExponentFirstVariableTriangle ∨
        D.exponentSet = cubicExponentSecondVariableTriangle := by
  let D := Classical.choice (exists_reducedCubicShadowData Q)
  have hEcard : D.exponentSet.card = 6 :=
    D.exponentSet_card.trans hQ
  have hshadowLower : 10 ≤ (cubicExponentShadow D.exponentSet).card :=
    cubicExponentShadow_card_ge_ten_of_card_six D.exponentSet hEcard
  have hshadowUpper : (cubicExponentShadow D.exponentSet).card ≤ 10 := by
    exact D.shadow_le_product.trans_eq hprod
  have hshadowEq : (cubicExponentShadow D.exponentSet).card = 10 := by
    omega
  exact ⟨D,
    cubicExponentSet_eq_coordinateTriangle_of_card_six_shadow_card_ten
      D.exponentSet hEcard hshadowEq⟩

/-- In the five-dimensional equality case, the reduced leading set lies in
one coordinate triangle. -/
theorem exists_reducedCubicShadowData_coordinateFactor_of_five
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 5)
    (hprod : Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) = 9) :
    ∃ D : ReducedCubicShadowData Q,
      CubicExponentSetHasCoordinateFactor D.exponentSet := by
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
    cubicExponentSet_hasCoordinateFactor_of_card_five_shadow_card_nine
      D.exponentSet hEcard hshadowEq⟩

end TernarySextic
