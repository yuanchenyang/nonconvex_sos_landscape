import TernarySextic.TernarySexticProof.BinaryFlat22ColonGrowthBudget
import TernarySextic.TernarySexticProof.BinaryFlat22GraphPresentationShadow
import TernarySextic.TernarySexticProof.BinaryFlat22PresentationShadowCombinatorics
import TernarySextic.TernarySexticProof.NonrealHomogeneousChart
import TernarySextic.TernarySexticProof.CommonFactor44SyzygyData
import Mathlib.Algebra.DualNumber

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-- The six ordinary ternary quadratic monomials. -/
def quadraticExponentLabels : Finset (BoundedExponentPair 2) := Finset.univ

/-- Quadratic monomials vanishing at the hidden-coordinate point. -/
def quadraticExponentHiddenPointIdeal :
    Finset (BoundedExponentPair 2) :=
  Finset.univ.filter fun s ↦ 1 ≤ (s.1 0).val + (s.1 1).val

/-- Quadratic monomials vanishing at the first-visible-coordinate point. -/
def quadraticExponentFirstPointIdeal :
    Finset (BoundedExponentPair 2) :=
  Finset.univ.filter fun s ↦ (s.1 0).val ≤ 1

/-- Quadratic monomials vanishing at the second-visible-coordinate point. -/
def quadraticExponentSecondPointIdeal :
    Finset (BoundedExponentPair 2) :=
  Finset.univ.filter fun s ↦ (s.1 1).val ≤ 1

abbrev QuadraticExponentSetHasCoordinatePoint
    (S : Finset (BoundedExponentPair 2)) : Prop :=
  S ⊆ quadraticExponentHiddenPointIdeal ∨
    S ⊆ quadraticExponentFirstPointIdeal ∨
    S ⊆ quadraticExponentSecondPointIdeal

theorem quadraticFourPivot_firstShadow_card_ge_eight :
    ∀ S : Finset (BoundedExponentPair 2),
      S.card = 4 → 8 ≤ (boundedExponentLinearShadow S).card := by
  native_decide

/-- The nine four-pivot equality shapes all vanish at one coordinate point. -/
theorem quadraticFourPivot_hasCoordinatePoint_of_firstShadow_eq_eight :
    ∀ S : Finset (BoundedExponentPair 2),
      S.card = 4 →
      (boundedExponentLinearShadow S).card = 8 →
      QuadraticExponentSetHasCoordinatePoint S := by
  native_decide

/-- Every four-pivot quadratic initial space with eight cubic successors has
exactly thirteen monomial quartic successors.  Consequently the `t = 2`
branch has only one possible nonmonomial prolongation direction to exclude. -/
theorem quadraticFourPivot_secondShadow_card_eq_thirteen_of_first_eq_eight :
    ∀ S : Finset (BoundedExponentPair 2),
      S.card = 4 →
      (boundedExponentLinearShadow S).card = 8 →
      (boundedExponentLinearShadow
        (boundedExponentLinearShadow S)).card = 13 := by
  native_decide

private theorem formMul_homogenizing_ne_zero_degreeTwo
    {f : Form 2} (hf : f ≠ 0) :
    formMul f homogenizingLinearForm ≠ 0 := by
  intro hzero
  apply hf
  apply formMulRight_injective homogenizingLinearForm_ne_zero
  simpa using hzero

private theorem formMul_variable_ne_zero_degreeTwo
    {f : Form 2} (hf : f ≠ 0) (j : Fin 2) :
    formMul f (variableLinearForm j) ≠ 0 := by
  intro hzero
  apply hf
  apply formMulRight_injective (variableLinearForm_ne_zero j)
  simpa using hzero

private theorem quadraticLeadingExponent_formMul_homogenizing
    (f : Form 2) (hf : f ≠ 0) :
    formLeadingExponent
        (formMul f homogenizingLinearForm)
        (formMul_homogenizing_ne_zero_degreeTwo hf) =
      boundedExponentHomogenizingSuccessor
        (formLeadingExponent f hf) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val]
  change MonomialOrder.lex.degree
      (formMul f homogenizingLinearForm).1 i =
    MonomialOrder.lex.degree f.1 i
  simp [formMul, homogenizingLinearForm]

private theorem quadraticLeadingExponent_formMul_variable
    (f : Form 2) (hf : f ≠ 0) (j : Fin 2) :
    formLeadingExponent
        (formMul f (variableLinearForm j))
        (formMul_variable_ne_zero_degreeTwo hf j) =
      boundedExponentVariableSuccessor (formLeadingExponent f hf) j := by
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hdegree : MonomialOrder.lex.degree
        (formMul f (variableLinearForm j)).1 =
      MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
    calc
      MonomialOrder.lex.degree
          (formMul f (variableLinearForm j)).1 =
          MonomialOrder.lex.degree f.1 +
            MonomialOrder.lex.degree (MvPolynomial.X j) := by
        exact MonomialOrder.lex.degree_mul hfval
          (MvPolynomial.X_ne_zero (R := ℝ) j)
      _ = MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
        rw [MonomialOrder.degree_X]
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val, hdegree]
  change (MonomialOrder.lex.degree f.1 +
      Finsupp.single j 1 : Fin 2 →₀ ℕ) i =
    MonomialOrder.lex.degree f.1 i + if i = j then 1 else 0
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

/-- The leading-monomial shadow of a quadratic subspace embeds in its actual
linear product. -/
theorem exists_quadraticExponentSet_card_and_shadow_le_product
    (V : Submodule ℝ (Form 2)) :
    ∃ E : Finset (BoundedExponentPair 2),
      E.card = Module.finrank ℝ V ∧
      (boundedExponentLinearShadow E).card ≤
        Module.finrank ℝ
          (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree_degree V
  let lead : S → BoundedExponentPair 2 := fun q ↦
    formLeadingExponent (q.1 : Form 2) (hSne q.1 q.2)
  let E : Finset (BoundedExponentPair 2) := Finset.univ.image lead
  have hleadInjective : Function.Injective lead := by
    intro q r hqr
    apply Subtype.ext
    apply hSdegree q.2 r.2
    apply Finsupp.ext
    intro i
    have hi := congrArg
      (fun s : BoundedExponentPair 2 ↦ (s.1 i).val) hqr
    simpa [lead, formLeadingExponent_val] using hi
  have hEcard : E.card = Module.finrank ℝ V := by
    dsimp only [E]
    rw [Finset.card_image_of_injective Finset.univ hleadInjective]
    simpa using hScard
  let P := submoduleProduct V (⊤ : Submodule ℝ (Form 1))
  have hshadowWitness :
      ∀ t : boundedExponentLinearShadow E,
        ∃ (f : Form 3) (hf : f ≠ 0),
          f ∈ P ∧ formLeadingExponent f hf = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hzx | hy
    · rcases Finset.mem_union.mp hzx with hz | hx
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hz
        obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
        let f : Form 3 := formMul (q.1 : Form 2) homogenizingLinearForm
        let hf : f ≠ 0 :=
          formMul_homogenizing_ne_zero_degreeTwo (hSne q.1 q.2)
        refine ⟨f, hf, formMul_mem_submoduleProduct q.1.2 (by simp), ?_⟩
        calc
          formLeadingExponent f hf =
              boundedExponentHomogenizingSuccessor
                (formLeadingExponent (q.1 : Form 2) (hSne q.1 q.2)) := by
            simpa [f] using quadraticLeadingExponent_formMul_homogenizing
              (q.1 : Form 2) (hSne q.1 q.2)
          _ = boundedExponentHomogenizingSuccessor s := by
            exact congrArg boundedExponentHomogenizingSuccessor
              (by simpa [lead] using hqs)
          _ = t.1 := hst
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hx
        obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
        let f : Form 3 := formMul (q.1 : Form 2) (variableLinearForm 0)
        let hf : f ≠ 0 :=
          formMul_variable_ne_zero_degreeTwo (hSne q.1 q.2) 0
        refine ⟨f, hf, formMul_mem_submoduleProduct q.1.2 (by simp), ?_⟩
        calc
          formLeadingExponent f hf =
              boundedExponentVariableSuccessor
                (formLeadingExponent (q.1 : Form 2) (hSne q.1 q.2)) 0 := by
            simpa [f] using quadraticLeadingExponent_formMul_variable
              (q.1 : Form 2) (hSne q.1 q.2) 0
          _ = boundedExponentVariableSuccessor s 0 := by
            exact congrArg (fun z ↦ boundedExponentVariableSuccessor z 0)
              (by simpa [lead] using hqs)
          _ = t.1 := hst
    · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
      let f : Form 3 := formMul (q.1 : Form 2) (variableLinearForm 1)
      let hf : f ≠ 0 :=
        formMul_variable_ne_zero_degreeTwo (hSne q.1 q.2) 1
      refine ⟨f, hf, formMul_mem_submoduleProduct q.1.2 (by simp), ?_⟩
      calc
        formLeadingExponent f hf =
            boundedExponentVariableSuccessor
              (formLeadingExponent (q.1 : Form 2) (hSne q.1 q.2)) 1 := by
          simpa [f] using quadraticLeadingExponent_formMul_variable
            (q.1 : Form 2) (hSne q.1 q.2) 1
        _ = boundedExponentVariableSuccessor s 1 := by
          exact congrArg (fun z ↦ boundedExponentVariableSuccessor z 1)
            (by simpa [lead] using hqs)
        _ = t.1 := hst
  choose f hf hmem hleading using hshadowWitness
  have hdegreeInjective : Function.Injective
      (fun t : boundedExponentLinearShadow E ↦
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
    linearIndependent_forms_of_injective_lexDegree f hf hdegreeInjective
  let g : boundedExponentLinearShadow E → P :=
    fun t ↦ ⟨f t, hmem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  have hcardLe : Fintype.card (boundedExponentLinearShadow E) ≤
      Module.finrank ℝ P := by
    calc
      Fintype.card (boundedExponentLinearShadow E) =
          Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
        (finrank_span_eq_card hLIg).symm
      _ ≤ Module.finrank ℝ P :=
        (Submodule.span ℝ (Set.range g)).finrank_le
  exact ⟨E, hEcard, by simpa [P] using hcardLe⟩

/-- Every honest four-dimensional quadratic equality case has one of the
nine coordinate-point initial shapes. -/
theorem exists_quadraticExponentSet_coordinatePoint_of_product_eq_eight
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ E : Finset (BoundedExponentPair 2),
      E.card = 4 ∧
      (boundedExponentLinearShadow E).card = 8 ∧
      QuadraticExponentSetHasCoordinatePoint E := by
  obtain ⟨E, hEcard, hshadowUpper⟩ :=
    exists_quadraticExponentSet_card_and_shadow_le_product V
  have hEfour : E.card = 4 := hEcard.trans hV
  have hshadowLower : 8 ≤ (boundedExponentLinearShadow E).card :=
    quadraticFourPivot_firstShadow_card_ge_eight E hEfour
  have hshadowEq : (boundedExponentLinearShadow E).card = 8 := by
    rw [hprod] at hshadowUpper
    omega
  exact ⟨E, hEfour, hshadowEq,
    quadraticFourPivot_hasCoordinatePoint_of_firstShadow_eq_eight
      E hEfour hshadowEq⟩

/-! # The exact numerical remainder in linear-shadow dimension eleven

Write `P = L S₁`, `A = L S₂`, and split the flat quadratic product as
`D = E ⊔ Q`, where `E = eP` and `Q = qL`.  If `dim P = 11`, the corrected
overlap formula says that the desired product budget is exactly

`dim (E ⊓ Q) ≤ 21 - dim A`.

Thus the degree-five Hilbert value and the actual overlap have to be
controlled together.  This is the precise replacement for the false
standalone colon-monotonicity assertion.  The final lemmas record the only
two exceptional numerical profiles: overlap three needs `dim A ≤ 18`, and
overlap four needs `dim A ≤ 17`.
-/

/-- In shadow dimension eleven, the coupled product budget follows exactly
from bounding the actual linear/quadratic overlap by the degree-five Hilbert
value. -/
theorem coupled_budget_of_shadow_eleven_of_overlap_le_degreeFiveHilbert
    (P : Submodule ℝ (Form 4)) (A D E Q : Submodule ℝ (Form 5))
    (hD : D = E ⊔ Q)
    (hE : Module.finrank ℝ E = Module.finrank ℝ P)
    (hQ : Module.finrank ℝ Q = 5)
    (hshadow : Module.finrank ℝ P = 11)
    (hcoupled : Module.finrank ℝ ↑(E ⊓ Q) ≤
      fixedDegreeHilbertValue 5 A) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 := by
  rw [coupled_budget_iff_degreeFive_growth_of_sup_decomposition
    P A D E Q hD hE hQ]
  rw [fixedDegreeHilbertValue_four, hshadow]
  omega

/-- The overlap-at-most-two part of shadow dimension eleven is automatic
as soon as the full product lies in a codimension-two ambient subspace. -/
theorem coupled_budget_of_shadow_eleven_of_overlap_le_two
    (P : Submodule ℝ (Form 4)) (A D E Q K : Submodule ℝ (Form 5))
    (hD : D = E ⊔ Q)
    (hE : Module.finrank ℝ E = Module.finrank ℝ P)
    (hQ : Module.finrank ℝ Q = 5)
    (hshadow : Module.finrank ℝ P = 11)
    (hAK : A ≤ K) (hK : Module.finrank ℝ K = 19)
    (hoverlap : Module.finrank ℝ ↑(E ⊓ Q) ≤ 2) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 := by
  apply coupled_budget_of_shadow_eleven_of_overlap_le_degreeFiveHilbert
    P A D E Q hD hE hQ hshadow
  have hAdim : Module.finrank ℝ A ≤ 19 := by
    rw [← hK]
    exact Submodule.finrank_mono hAK
  rw [fixedDegreeHilbertValue_five]
  omega

/-- With overlap at most three, one extra degree-five quotient direction
beyond the fixed flat quotient closes the budget. -/
theorem coupled_budget_of_shadow_eleven_of_overlap_le_three
    (P : Submodule ℝ (Form 4)) (A D E Q : Submodule ℝ (Form 5))
    (hD : D = E ⊔ Q)
    (hE : Module.finrank ℝ E = Module.finrank ℝ P)
    (hQ : Module.finrank ℝ Q = 5)
    (hshadow : Module.finrank ℝ P = 11)
    (hA : Module.finrank ℝ A ≤ 18)
    (hoverlap : Module.finrank ℝ ↑(E ⊓ Q) ≤ 3) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 := by
  apply coupled_budget_of_shadow_eleven_of_overlap_le_degreeFiveHilbert
    P A D E Q hD hE hQ hshadow
  rw [fixedDegreeHilbertValue_five]
  omega

/-- Maximal overlap four requires precisely the persistent Hilbert value
four, equivalently `dim (L S₂) ≤ 17`. -/
theorem coupled_budget_of_shadow_eleven_of_overlap_le_four
    (P : Submodule ℝ (Form 4)) (A D E Q : Submodule ℝ (Form 5))
    (hD : D = E ⊔ Q)
    (hE : Module.finrank ℝ E = Module.finrank ℝ P)
    (hQ : Module.finrank ℝ Q = 5)
    (hshadow : Module.finrank ℝ P = 11)
    (hA : Module.finrank ℝ A ≤ 17)
    (hoverlap : Module.finrank ℝ ↑(E ⊓ Q) ≤ 4) :
    Module.finrank ℝ A ≤ Module.finrank ℝ D + 5 := by
  apply coupled_budget_of_shadow_eleven_of_overlap_le_degreeFiveHilbert
    P A D E Q hD hE hQ hshadow
  rw [fixedDegreeHilbertValue_five]
  omega

/-- Scalar form of the same coupling.  It is convenient when a normalized
presentation proves the degree-five estimate and overlap estimate as
ordinary natural-number inequalities. -/
theorem shadowEleven_budget_of_degreeFive_overlap_coupling
    (A D r : ℕ)
    (hD : D + r = 16)
    (hcoupled : A + r ≤ 21) :
    A ≤ D + 5 := by
  omega

/-! The elementary quartic hyperplane used in the one-binary-cofactor
maximal-overlap case. -/

/-- Multiply cubic coefficients by a displayed pair of linear forms. -/
def linearPairCubicProductMap (a : Fin 2 → Form 1) :
    (Fin 2 → Form 3) →ₗ[ℝ] Form 4 where
  toFun v := formMul (a 0) (v 0) + formMul (a 1) (v 1)
  map_add' v w := by
    simp [formMul_add_right]
    abel
  map_smul' r v := by simp [formMul_smul_right]

/-- Quadratic multiples of the Koszul relation for a linear pair. -/
def linearPairCubicKoszulMap (a : Fin 2 → Form 1) :
    Form 2 →ₗ[ℝ] (Fin 2 → Form 3) where
  toFun t := ![formMul (a 1) t, -formMul (a 0) t]
  map_add' t s := by
    funext i
    fin_cases i
    · simp [formMul_add_right]
    · simp [formMul_add_right]
      abel
  map_smul' r t := by
    funext i
    fin_cases i <;> simp [formMul_smul_right]

theorem linearPairCubicKoszulMap_mem_ker
    (a : Fin 2 → Form 1) (t : Form 2) :
    linearPairCubicKoszulMap a t ∈
      LinearMap.ker (linearPairCubicProductMap a) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [linearPairCubicProductMap, linearPairCubicKoszulMap, formMul]
  ring

theorem linearPairCubicKoszulMap_injective
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Function.Injective (linearPairCubicKoszulMap a) := by
  intro t s hts
  have hcoord := congrFun hts (0 : Fin 2)
  apply Subtype.ext
  have hval := congrArg Subtype.val hcoord
  exact mul_left_cancel₀
    (by
      intro hzero
      exact LinearIndependent.ne_zero (1 : Fin 2) haLI
        (Subtype.ext hzero))
    hval

/-- The quartics divisible by one of two independent linear forms occupy at
most fourteen dimensions.  Hence they form a proper subspace of `S₄`. -/
theorem finrank_range_linearPairCubicProductMap_le_fourteen
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ (LinearMap.range (linearPairCubicProductMap a)) ≤ 14 := by
  have hkoszulRange : LinearMap.range (linearPairCubicKoszulMap a) ≤
      LinearMap.ker (linearPairCubicProductMap a) := by
    rintro _ ⟨t, rfl⟩
    exact linearPairCubicKoszulMap_mem_ker a t
  have hkerLower : 6 ≤ Module.finrank ℝ
      (LinearMap.ker (linearPairCubicProductMap a)) := by
    calc
      6 = Module.finrank ℝ (Form 2) := finrank_form_two.symm
      _ = Module.finrank ℝ
          (LinearMap.range (linearPairCubicKoszulMap a)) := by
        symm
        exact LinearMap.finrank_range_of_inj
          (linearPairCubicKoszulMap_injective haLI)
      _ ≤ Module.finrank ℝ
          (LinearMap.ker (linearPairCubicProductMap a)) :=
        Submodule.finrank_mono hkoszulRange
  have hrankNullity :=
    (linearPairCubicProductMap a).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → Form 3) = 20 := by
    rw [Module.finrank_pi_fintype, finrank_form_three]
    norm_num
  rw [hdomain] at hrankNullity
  omega

theorem submoduleProduct_span_pair_cubic_eq_range
    (a : Fin 2 → Form 1) :
    submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 3)) =
      LinearMap.range (linearPairCubicProductMap a) := by
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  simp only [Submodule.pi_top, Submodule.map_top]
  congr 1
  apply LinearMap.ext
  intro v
  rw [indexedFormMulMap_apply, Fin.sum_univ_two]
  rfl

theorem finrank_submoduleProduct_span_pair_cubic_le_fourteen
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ
      (submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 3))) ≤ 14 := by
  rw [submoduleProduct_span_pair_cubic_eq_range]
  exact finrank_range_linearPairCubicProductMap_le_fourteen haLI

theorem submoduleProduct_span_pair_cubic_ne_top
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 3)) ≠ ⊤ := by
  intro htop
  have hle := finrank_submoduleProduct_span_pair_cubic_le_fourteen haLI
  rw [htop, finrank_top, finrank_form_four] at hle
  omega

/-! ## The real-point branch of quadratic persistence

If the four quadrics vanish at a real projective point, their degree-two
space is contained in the ideal generated by two independent linear forms.
Associativity then places every quadratic prolongation in the proper
quartic hyperplane constructed above.  This is the complete real-point
part of the `4,8` quadratic Gotzmann case; the conjugate-pair and tangent
length-two cases require the remaining inverse-system argument. -/

/-- Associativity embeds the quadratic prolongation of a subspace contained
in a two-linear-form ideal into the corresponding quartic ideal. -/
theorem quadraticSecondProduct_le_linearPairCubicProduct
    (V : Submodule ℝ (Form 2)) (a : Fin 2 → Form 1)
    (hV : V ≤ submoduleProduct (Submodule.span ℝ (Set.range a))
      (⊤ : Submodule ℝ (Form 1))) :
    submoduleProduct V (⊤ : Submodule ℝ (Form 2)) ≤
      submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 3)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.span_induction
    (p := fun f _hf ↦ formMul f (x.2 : Form 2) ∈
      submoduleProduct (Submodule.span ℝ (Set.range a))
        (⊤ : Submodule ℝ (Form 3)))
    ?_ ?_ ?_ ?_ (hV x.1.2)
  · intro f hf
    obtain ⟨z, rfl⟩ := hf
    have htarget : formMul (z.1 : Form 1)
        (formMul (z.2 : Form 1) (x.2 : Form 2)) ∈
        submoduleProduct (Submodule.span ℝ (Set.range a))
          (⊤ : Submodule ℝ (Form 3)) :=
      formMul_mem_submoduleProduct z.1.2 (by simp)
    have hassoc : formMul
          (formMul (z.1 : Form 1) (z.2 : Form 1)) (x.2 : Form 2) =
        formMul (z.1 : Form 1)
          (formMul (z.2 : Form 1) (x.2 : Form 2)) := by
      apply Subtype.ext
      simp only [formMul]
      ring
    rwa [hassoc]
  · simp
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_left]
    exact Submodule.add_mem _ hfmem hgmem
  · intro c f _hf hfmem
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hfmem

/-- Four-quadratic persistence in the branch where the quadratic space is
contained in the ideal of a real point. -/
theorem finrank_quadraticSecondProduct_le_fourteen_of_le_linearPair
    (V : Submodule ℝ (Form 2)) {a : Fin 2 → Form 1}
    (haLI : LinearIndependent ℝ a)
    (hV : V ≤ submoduleProduct (Submodule.span ℝ (Set.range a))
      (⊤ : Submodule ℝ (Form 1))) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 14 := by
  calc
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤
        Module.finrank ℝ
          (submoduleProduct (Submodule.span ℝ (Set.range a))
            (⊤ : Submodule ℝ (Form 3))) :=
      Submodule.finrank_mono
        (quadraticSecondProduct_le_linearPairCubicProduct V a hV)
    _ ≤ 14 := finrank_submoduleProduct_span_pair_cubic_le_fourteen haLI

/-! ## The conjugate-pair branch

A conjugate pair is most economically retained as evaluation in its
two-dimensional real residue field.  Multiplicativity puts every product
of a vanishing quadric in the degree-four evaluation kernel.  That kernel
has real codimension two, so this branch gives the sharper bound `13`.
-/

/-- Evaluation of tagged degree-`d` forms at the point encoded by a linear
evaluation map. -/
def pointFormEvaluation
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (d : ℕ) : Form d →ₗ[ℝ] K :=
  (evalLinear (evalPoint rho₁)).comp (complexifyForm K)

@[simp] theorem pointFormEvaluation_apply
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) {d : ℕ} (f : Form d) :
    pointFormEvaluation rho₁ d f =
      MvPolynomial.eval (evalPoint rho₁) (complexifyForm K f) := by
  rfl

/-- Quadrics vanishing at a point with two-dimensional real residue field
have a degree-four product of dimension at most thirteen.  This includes
the nonreal conjugate-pair equality case without choosing an isomorphism
of the residue field with `ℂ`. -/
theorem finrank_quadraticSecondProduct_le_thirteen_of_nonrealEvaluation
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ x y : Form 1,
      rho₂ (formMul x y) = rho₁ x * rho₁ y)
    (e : Form 1) (he : rho₁ e = 1)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (V : Submodule ℝ (Form 2)) (hV : V ≤ LinearMap.ker rho₂) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 13 := by
  let rho₄ : Form 4 →ₗ[ℝ] K := pointFormEvaluation rho₁ 4
  have hrho₄ : Function.Surjective rho₄ := by
    intro z
    obtain ⟨q, hq⟩ := hrho₂ z
    refine ⟨formMul q (formMul e e), ?_⟩
    change MvPolynomial.eval (evalPoint rho₁)
        (complexifyForm K (formMul q (formMul e e))) = z
    rw [complexifyForm_formMul, map_mul,
      eval_complexifyForm_two rho₁ rho₂ hmul,
      complexifyForm_formMul, map_mul,
      eval_complexifyForm_one, hq, he]
    simp
  have hproductLe :
      submoduleProduct V (⊤ : Submodule ℝ (Form 2)) ≤
        LinearMap.ker rho₄ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change rho₄ (formMul (x.1 : Form 2) (x.2 : Form 2)) = 0
    change MvPolynomial.eval (evalPoint rho₁)
        (complexifyForm K
          (formMul (x.1 : Form 2) (x.2 : Form 2))) = 0
    rw [complexifyForm_formMul, map_mul,
      eval_complexifyForm_two rho₁ rho₂ hmul]
    have hxzero : rho₂ (x.1 : Form 2) = 0 :=
      LinearMap.mem_ker.mp (hV x.1.2)
    rw [hxzero, zero_mul]
  have hker : Module.finrank ℝ (LinearMap.ker rho₄) = 13 := by
    have hrange : LinearMap.range rho₄ = ⊤ :=
      LinearMap.range_eq_top.mpr hrho₄
    have hnullity := rho₄.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hK, finrank_form_four] at hnullity
    omega
  rw [← hker]
  exact Submodule.finrank_mono hproductLe

/-! ## The tangent double-point branch

The residue algebra of a tangent length-two scheme is the real dual-number
algebra.  Once its compatible degree-two and degree-four evaluations are
displayed, the same kernel argument is purely linear algebra. -/

/-- A quadratic space killed by an onto dual-number evaluation has
thirteen-dimensional quadratic prolongation, provided degree-four
evaluation is multiplicative on products of quadrics.  The pair of dual
coordinates is precisely `(value, directional derivative)`. -/
theorem finrank_quadraticSecondProduct_le_thirteen_of_tangentEvaluation
    (rho₂ : Form 2 →ₗ[ℝ] DualNumber ℝ)
    (rho₄ : Form 4 →ₗ[ℝ] DualNumber ℝ)
    (hmul : ∀ q s : Form 2,
      rho₄ (formMul q s) = rho₂ q * rho₂ s)
    (hrho₄ : Function.Surjective rho₄)
    (V : Submodule ℝ (Form 2)) (hV : V ≤ LinearMap.ker rho₂) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 13 := by
  have hproductLe :
      submoduleProduct V (⊤ : Submodule ℝ (Form 2)) ≤
        LinearMap.ker rho₄ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change rho₄ (formMul (x.1 : Form 2) (x.2 : Form 2)) = 0
    rw [hmul]
    have hxzero : rho₂ (x.1 : Form 2) = 0 :=
      LinearMap.mem_ker.mp (hV x.1.2)
    rw [hxzero, zero_mul]
  have hdual : Module.finrank ℝ (DualNumber ℝ) = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2
    rw [Module.finrank_prod]
    simp
  have hker : Module.finrank ℝ (LinearMap.ker rho₄) = 13 := by
    have hrange : LinearMap.range rho₄ = ⊤ :=
      LinearMap.range_eq_top.mpr hrho₄
    have hnullity := rho₄.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, hdual, finrank_form_four] at hnullity
    omega
  rw [← hker]
  exact Submodule.finrank_mono hproductLe

/-! ## Uniform `(1,2)` complete-intersection endpoint -/

/-- Degree-four products generated by one linear and one quadratic form. -/
def linearQuadraticQuarticProductMap (n : Form 1) (q : Form 2) :
    (Form 3 × Form 2) →ₗ[ℝ] Form 4 where
  toFun x := formMul n x.1 + formMul q x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, formMul_add_right]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, formMul_smul_right,
      RingHom.id_apply]
    module

/-- The three-dimensional Koszul family in the kernel of the `(1,2)`
degree-four presentation. -/
def linearQuadraticQuarticKoszulMap (n : Form 1) (q : Form 2) :
    Form 1 →ₗ[ℝ] (Form 3 × Form 2) where
  toFun t := (formMul q t, -formMul n t)
  map_add' x y := by
    apply Prod.ext
    · simp [formMul_add_right]
    · simp only [Prod.snd_add, formMul_add_right]
      abel
  map_smul' c x := by
    apply Prod.ext <;> simp [formMul_smul_right]

theorem linearQuadraticQuarticKoszulMap_mem_ker
    (n : Form 1) (q : Form 2) (t : Form 1) :
    linearQuadraticQuarticKoszulMap n q t ∈
      LinearMap.ker (linearQuadraticQuarticProductMap n q) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [linearQuadraticQuarticProductMap,
    linearQuadraticQuarticKoszulMap, formMul]
  ring

theorem linearQuadraticQuarticKoszulMap_injective
    (n : Form 1) {q : Form 2} (hq : q ≠ 0) :
    Function.Injective (linearQuadraticQuarticKoszulMap n q) := by
  intro x y hxy
  have hfirst := congrArg Prod.fst hxy
  exact formMulLeft_injective hq hfirst

/-- The degree-four part of a `(1,2)` ideal has dimension at most thirteen.
No relative-primality assumption is needed for this upper bound. -/
theorem finrank_range_linearQuadraticQuarticProductMap_le_thirteen
    (n : Form 1) {q : Form 2} (hq : q ≠ 0) :
    Module.finrank ℝ
        (LinearMap.range (linearQuadraticQuarticProductMap n q)) ≤ 13 := by
  have hkoszul :
      LinearMap.range (linearQuadraticQuarticKoszulMap n q) ≤
        LinearMap.ker (linearQuadraticQuarticProductMap n q) := by
    rintro _ ⟨t, rfl⟩
    exact linearQuadraticQuarticKoszulMap_mem_ker n q t
  have hker : 3 ≤ Module.finrank ℝ
      (LinearMap.ker (linearQuadraticQuarticProductMap n q)) := by
    calc
      3 = Module.finrank ℝ (Form 1) := finrank_form_one.symm
      _ = Module.finrank ℝ
          (LinearMap.range (linearQuadraticQuarticKoszulMap n q)) := by
        symm
        exact LinearMap.finrank_range_of_inj
          (linearQuadraticQuarticKoszulMap_injective n hq)
      _ ≤ Module.finrank ℝ
          (LinearMap.ker (linearQuadraticQuarticProductMap n q)) :=
        Submodule.finrank_mono hkoszul
  have hnullity :=
    (linearQuadraticQuarticProductMap n q).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Form 3 × Form 2) = 16 := by
    rw [Module.finrank_prod, finrank_form_three, finrank_form_two]
  rw [hdomain] at hnullity
  omega

/-- A four-plane containing all quadratic multiples of a nonzero linear
form is a `(1,2)` degree-two complete-intersection space. -/
theorem exists_linearQuadratic_decomposition_of_linearFactorQuadrics_le
    (V : Submodule ℝ (Form 2)) {n : Form 1} (hn : n ≠ 0)
    (hV : Module.finrank ℝ V = 4)
    (hnV : linearFactorQuadrics n ≤ V) :
    ∃ q : Form 2, q ≠ 0 ∧ q ∈ V ∧
      V = linearFactorQuadrics n ⊔ ℝ ∙ q := by
  let H : Submodule ℝ (Form 2) := linearFactorQuadrics n
  have hH : Module.finrank ℝ H = 3 := finrank_linearFactorQuadrics hn
  have hne : H ≠ V := by
    intro heq
    have hdim := congrArg (fun W : Submodule ℝ (Form 2) ↦
      Module.finrank ℝ W) heq
    change Module.finrank ℝ H = Module.finrank ℝ V at hdim
    omega
  have hlt : H < V := lt_of_le_of_ne hnV hne
  obtain ⟨q, hqV, hqH⟩ := SetLike.exists_of_lt hlt
  have hq : q ≠ 0 := by
    intro hzero
    apply hqH
    rw [hzero]
    exact H.zero_mem
  have hdis : Disjoint H (ℝ ∙ q) :=
    Submodule.disjoint_span_singleton_of_notMem hqH
  have hsupLe : H ⊔ ℝ ∙ q ≤ V :=
    sup_le hnV ((Submodule.span_singleton_le_iff_mem q V).mpr hqV)
  have hsupDim : Module.finrank ℝ
      ↑(H ⊔ (ℝ ∙ q : Submodule ℝ (Form 2))) = 4 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H
      (ℝ ∙ q : Submodule ℝ (Form 2))
    rw [hdis.eq_bot, finrank_bot, finrank_span_singleton hq, hH] at hgrass
    omega
  refine ⟨q, hq, hqV, ?_⟩
  symm
  exact Submodule.eq_of_le_of_finrank_eq hsupLe (by rw [hsupDim, hV])

/-- Uniform quadratic persistence from the single structural statement
that `V` contains the three quadrics divisible by a nonzero line. -/
theorem finrank_quadraticSecondProduct_le_thirteen_of_linearFactor_le
    (V : Submodule ℝ (Form 2)) {n : Form 1} (hn : n ≠ 0)
    (hV : Module.finrank ℝ V = 4)
    (hnV : linearFactorQuadrics n ≤ V) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 13 := by
  obtain ⟨q, hq, _hqV, hdecomp⟩ :=
    exists_linearQuadratic_decomposition_of_linearFactorQuadrics_le
      V hn hV hnV
  have hproductLe : submoduleProduct V (⊤ : Submodule ℝ (Form 2)) ≤
      LinearMap.range (linearQuadraticQuarticProductMap n q) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : (x.1 : Form 2) ∈ linearFactorQuadrics n ⊔ ℝ ∙ q := by
      rw [← hdecomp]
      exact x.1.2
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha⟩ := hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg
    refine ⟨(formMul a (x.2 : Form 2), c • (x.2 : Form 2)), ?_⟩
    apply Subtype.ext
    have hfgVal := congrArg Subtype.val hfg
    have haVal := congrArg Subtype.val ha
    have hcVal := congrArg Subtype.val hc
    change (formMul n (formMul a (x.2 : Form 2)) +
        formMul q (c • (x.2 : Form 2))).1 =
      (formMul (x.1 : Form 2) (x.2 : Form 2)).1
    simp only [formMul, Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul]
    simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul] at hfgVal haVal hcVal
    change n.1 * a.1 = f.1 at haVal
    linear_combination (x.2 : Form 2).1 * haVal +
      (x.2 : Form 2).1 * hcVal + (x.2 : Form 2).1 * hfgVal
  calc
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤
        Module.finrank ℝ
          (LinearMap.range (linearQuadraticQuarticProductMap n q)) :=
      Submodule.finrank_mono hproductLe
    _ ≤ 13 := finrank_range_linearQuadraticQuarticProductMap_le_thirteen n hq

/-- Hilbert--Burch structural form of the sole quadratic equality-case
classification still needed: a `4,8` quadratic space contains all three
multiples of some nonzero line. -/
def HasQuadraticFourEightLinearFactorBlock : Prop :=
  ∀ V : Submodule ℝ (Form 2),
    Module.finrank ℝ V = 4 →
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8 →
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V

/-- The Hilbert--Burch line-block statement gives the sharp quadratic
Gotzmann persistence value `13` (and hence the requested bound `14`). -/
theorem finrank_quadraticSecondProduct_le_thirteen_of_four_eight
    (hblock : HasQuadraticFourEightLinearFactorBlock)
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4)
    (hshadow : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 13 := by
  obtain ⟨n, hn, hnV⟩ := hblock V hV hshadow
  exact finrank_quadraticSecondProduct_le_thirteen_of_linearFactor_le
    V hn hV hnV

/-! ## The two reduced quadratic equality normal forms -/

/-! The following small row-reduction package is deliberately specialized
to quadrics.  It is the degree-two analogue of the cubic reduced-basis
machinery, but retains only the data used in the `4,8` calculation. -/

/-- Coefficients of a quadric at the leading monomials of a finite family. -/
def quadraticFamilyLeadingCoefficientMap
    {ι : Type*} [Fintype ι] (q : ι → Form 2) :
    Form 2 →ₗ[ℝ] (ι → ℝ) where
  toFun f i := f.1.coeff (MonomialOrder.lex.degree (q i).1)
  map_add' f g := by funext i; simp
  map_smul' c f := by funext i; simp

@[simp] theorem quadraticFamilyLeadingCoefficientMap_apply
    {ι : Type*} [Fintype ι] (q : ι → Form 2) (f : Form 2) (i : ι) :
    quadraticFamilyLeadingCoefficientMap q f i =
      f.1.coeff (MonomialOrder.lex.degree (q i).1) := rfl

/-- The leading-coefficient columns of a quadratic echelon family are
independent. -/
theorem linearIndependent_quadraticFamilyLeadingCoefficientMap
    {ι : Type*} [Fintype ι]
    (q : ι → Form 2) (hne : ∀ i, q i ≠ 0)
    (hinj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1)) :
    LinearIndependent ℝ
      (fun i ↦ quadraticFamilyLeadingCoefficientMap q (q i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let active : Finset ι := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hactive : active.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
  let degrees : Finset m.syn :=
    active.image (fun j ↦ m.toSyn (m.degree (q j).1))
  have hdegrees : degrees.Nonempty := hactive.image _
  let delta : m.syn := degrees.max' hdegrees
  have hdeltaMem : delta ∈ degrees := Finset.max'_mem degrees hdegrees
  obtain ⟨j, hjactive, hjdegree⟩ := Finset.mem_image.mp hdeltaMem
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hjactive).2
  have hcoeff :
      ∑ k, c k * (q k).1.coeff (m.degree (q j).1) = 0 := by
    have hval := congrArg (fun v : ι → ℝ ↦ v j) hc
    simpa [quadraticFamilyLeadingCoefficientMap] using hval
  have hsum := hcoeff
  rw [Finset.sum_eq_single j] at hsum
  · have hjval : (q j).1 ≠ 0 := by
      intro hzero
      exact hne j (Subtype.ext hzero)
    have hjlead : (q j).1.coeff (m.degree (q j).1) ≠ 0 :=
      m.coeff_degree_ne_zero_iff.mpr hjval
    exact hjc ((mul_eq_zero.mp hsum).resolve_right hjlead)
  · intro k _hk hkj
    by_cases hck : c k = 0
    · simp [hck]
    · have hkactive : k ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
      have hkdegreeMem : m.toSyn (m.degree (q k).1) ∈ degrees :=
        Finset.mem_image.mpr ⟨k, hkactive, rfl⟩
      have hle : m.toSyn (m.degree (q k).1) ≤
          m.toSyn (m.degree (q j).1) := by
        have := Finset.le_max' degrees _ hkdegreeMem
        simpa [delta, hjdegree] using this
      have hdegreeNe : m.degree (q k).1 ≠ m.degree (q j).1 := by
        intro heq
        exact hkj (hinj heq)
      have hsynNe : m.toSyn (m.degree (q k).1) ≠
          m.toSyn (m.degree (q j).1) := by
        intro heq
        exact hdegreeNe (m.toSyn.injective heq)
      have hlt : m.degree (q k).1 ≺[m] m.degree (q j).1 :=
        lt_of_le_of_ne hle hsynNe
      rw [m.coeff_eq_zero_of_lt hlt, mul_zero]
  · simp

private theorem linearIndependent_quadraticFinsetSubtype
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S) :
    LinearIndependent ℝ (fun i : S ↦ (i.1 : V)) := by
  let q : S → Form 2 := fun i ↦ (i.1 : Form 2)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  apply LinearIndependent.of_comp V.subtype
  simpa [q] using
    (linearIndependent_forms_of_injective_lexDegree q hqne hqdegree)

private def quadraticFinsetLeadingProjection
    (V : Submodule ℝ (Form 2)) (S : Finset V) :
    V →ₗ[ℝ] (S → ℝ) :=
  (quadraticFamilyLeadingCoefficientMap
    (fun i : S ↦ (i.1 : Form 2))).comp V.subtype

@[simp] private theorem quadraticFinsetLeadingProjection_apply
    (V : Submodule ℝ (Form 2)) (S : Finset V) (f : V) (i : S) :
    quadraticFinsetLeadingProjection V S f i =
      (f.1 : Form 2).1.coeff
        (MonomialOrder.lex.degree ((i.1 : Form 2).1)) := rfl

private theorem quadraticFinsetLeadingProjection_injective
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S) :
    Function.Injective (quadraticFinsetLeadingProjection V S) := by
  classical
  let b : S → V := fun i ↦ i.1
  have hbLI : LinearIndependent ℝ b := by
    simpa [b] using linearIndependent_quadraticFinsetSubtype
      V S hSne hSdegree
  have hbspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    exact LinearIndependent.span_eq_top_of_card_eq_finrank'
      (K := ℝ) (V := V) (ι := S) (b := b) hbLI
      (by simpa using hScard)
  intro f g hfg
  by_contra hne
  let z : V := f - g
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hzmem : z ∈ Submodule.span ℝ (Set.range b) := by
    rw [hbspan]
    trivial
  obtain ⟨c, hsum⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hzmem
  have hcne : c ≠ 0 := by
    intro hc
    apply hz
    rw [← hsum, hc]
    simp
  have hactive : (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hcne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let q : S → Form 2 := fun i ↦ (i.1 : Form 2)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  obtain ⟨k, _hck, hkdegree⟩ :=
    exists_lexDegree_sum_eq_of_active q hqne hqdegree c hactive
  have hsumForm : ∑ i, c i • q i = (z.1 : Form 2) := by
    have hval := congrArg V.subtype hsum
    simpa [b, q] using hval
  rw [hsumForm] at hkdegree
  have hzlead : (z.1 : Form 2).1.coeff
      (MonomialOrder.lex.degree (q k).1) ≠ 0 := by
    rw [← hkdegree]
    apply MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr
    intro hzero
    exact hz (Subtype.ext (Subtype.ext hzero))
  have hzproj : quadraticFinsetLeadingProjection V S z = 0 := by
    ext i
    change quadraticFinsetLeadingProjection V S f i -
        quadraticFinsetLeadingProjection V S g i = 0
    rw [congrFun hfg i, sub_self]
  have hzcoeff := congrArg (fun w : S → ℝ ↦ w k) hzproj
  simp only [quadraticFinsetLeadingProjection_apply, Pi.zero_apply] at hzcoeff
  exact hzlead hzcoeff

private noncomputable def quadraticFinsetLeadingEquiv
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S) :
    V ≃ₗ[ℝ] (S → ℝ) := by
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simpa using hScard.symm
  exact LinearMap.linearEquivOfInjective (K := ℝ) (V := V) (V₂ := S → ℝ)
    (quadraticFinsetLeadingProjection V S)
    (quadraticFinsetLeadingProjection_injective
      V S hScard hSne hSdegree) hdim

private noncomputable def reducedQuadraticFamily
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S) :
    S → V := fun i ↦
  (quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).symm
    (Pi.single i 1)

private theorem reducedQuadraticFamily_coeff
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S)
    (i j : S) :
    (((reducedQuadraticFamily V S hScard hSne hSdegree i).1 : Form 2).1.coeff
        (MonomialOrder.lex.degree ((j.1 : Form 2).1))) =
      (Pi.single i (1 : ℝ) : S → ℝ) j := by
  have h := congrArg (fun v : S → ℝ ↦ v j)
    ((quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).apply_symm_apply
      (Pi.single i 1))
  change quadraticFinsetLeadingProjection V S
      ((quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).symm
        (Pi.single i 1)) j = (Pi.single i (1 : ℝ) : S → ℝ) j
  exact h

private theorem reducedQuadraticFamily_ne
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S)
    (i : S) :
    reducedQuadraticFamily V S hScard hSne hSdegree i ≠ 0 := by
  intro hzero
  have h := reducedQuadraticFamily_coeff
    V S hScard hSne hSdegree i i
  rw [hzero] at h
  simp at h

private theorem exists_quadraticLexDegree_eq_finset_member
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S)
    (f : V) (hf : f ≠ 0) :
    ∃ k : S, MonomialOrder.lex.degree ((f.1 : Form 2).1) =
      MonomialOrder.lex.degree ((k.1 : Form 2).1) := by
  classical
  let b : S → V := fun i ↦ i.1
  have hbLI : LinearIndependent ℝ b := by
    simpa [b] using linearIndependent_quadraticFinsetSubtype
      V S hSne hSdegree
  have hbspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    exact LinearIndependent.span_eq_top_of_card_eq_finrank'
      (K := ℝ) (V := V) (ι := S) (b := b) hbLI
      (by simpa using hScard)
  have hfmem : f ∈ Submodule.span ℝ (Set.range b) := by
    rw [hbspan]
    trivial
  obtain ⟨c, hsum⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hfmem
  have hcne : c ≠ 0 := by
    intro hc
    apply hf
    rw [← hsum, hc]
    simp
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hcne
  have hactive : (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let q : S → Form 2 := fun i ↦ (i.1 : Form 2)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  obtain ⟨k, _hck, hkdegree⟩ :=
    exists_lexDegree_sum_eq_of_active q hqne hqdegree c hactive
  have hsumForm : ∑ i, c i • q i = (f.1 : Form 2) := by
    have hval := congrArg V.subtype hsum
    simpa [b, q] using hval
  rw [hsumForm] at hkdegree
  exact ⟨k, hkdegree⟩

private theorem reducedQuadraticFamily_degree
    (V : Submodule ℝ (Form 2)) (S : Finset V)
    (hScard : S.card = Module.finrank ℝ V)
    (hSne : ∀ q ∈ S, (q.1 : Form 2) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : V ↦ MonomialOrder.lex.degree (q.1 : Form 2).1) S)
    (i : S) :
    MonomialOrder.lex.degree
        (((reducedQuadraticFamily V S hScard hSne hSdegree i).1 : Form 2).1) =
      MonomialOrder.lex.degree ((i.1 : Form 2).1) := by
  let r := reducedQuadraticFamily V S hScard hSne hSdegree
  obtain ⟨k, hkdegree⟩ := exists_quadraticLexDegree_eq_finset_member
    V S hScard hSne hSdegree (r i)
      (reducedQuadraticFamily_ne V S hScard hSne hSdegree i)
  have hleadNe :
      (((r i).1 : Form 2).1.coeff
          (MonomialOrder.lex.degree (((r i).1 : Form 2).1))) ≠ 0 := by
    apply MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr
    intro hzero
    exact reducedQuadraticFamily_ne V S hScard hSne hSdegree i
      (Subtype.ext (Subtype.ext hzero))
  rw [hkdegree,
    reducedQuadraticFamily_coeff V S hScard hSne hSdegree i k] at hleadNe
  have hik : i = k := by
    by_contra hik
    simp [hik] at hleadNe
  simpa [hik] using hkdegree

/-- Minimal degree-two reduced-echelon package. -/
structure ReducedQuadraticBasisData (V : Submodule ℝ (Form 2)) where
  index : Finset V
  basis : index → V
  index_card : index.card = Module.finrank ℝ V
  basis_ne : ∀ i, basis i ≠ 0
  pivot_injective : Function.Injective
    (fun i : index ↦ MonomialOrder.lex.degree ((i.1 : Form 2).1))
  reduced : ∀ i j,
    ((basis i).1 : Form 2).1.coeff
        (MonomialOrder.lex.degree ((j.1 : Form 2).1)) =
      (Pi.single i (1 : ℝ) : index → ℝ) j
  basis_leading : ∀ i,
    MonomialOrder.lex.degree ((basis i).1 : Form 2).1 =
      MonomialOrder.lex.degree ((i.1 : Form 2).1)
  basis_linearIndependent : LinearIndependent ℝ basis
  basis_span : Submodule.span ℝ (Set.range basis) = ⊤

/-- Every quadratic subspace has a reduced basis at its echelon pivots. -/
theorem exists_reducedQuadraticBasisData
    (V : Submodule ℝ (Form 2)) :
    Nonempty (ReducedQuadraticBasisData V) := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree_degree V
  let r := reducedQuadraticFamily V S hScard hSne hSdegree
  have hrLI : LinearIndependent ℝ r := by
    apply LinearIndependent.of_comp
      (quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).toLinearMap
    have hcomp :
        (quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).toLinearMap ∘ r =
          fun i : S ↦ Pi.single i (1 : ℝ) := by
      funext i
      exact (quadraticFinsetLeadingEquiv V S hScard hSne hSdegree).apply_symm_apply _
    rw [hcomp]
    exact Pi.linearIndependent_single_one S ℝ
  have hrspan : Submodule.span ℝ (Set.range r) = ⊤ := by
    exact LinearIndependent.span_eq_top_of_card_eq_finrank'
      (K := ℝ) (V := V) (ι := S) (b := r) hrLI
      (by simpa using hScard)
  refine ⟨{
    index := S
    basis := r
    index_card := hScard
    basis_ne := reducedQuadraticFamily_ne V S hScard hSne hSdegree
    pivot_injective := ?_
    reduced := reducedQuadraticFamily_coeff V S hScard hSne hSdegree
    basis_leading := reducedQuadraticFamily_degree
      V S hScard hSne hSdegree
    basis_linearIndependent := hrLI
    basis_span := hrspan }⟩
  intro i j hij
  apply Subtype.ext
  exact hSdegree i.2 j.2 hij

/-- Leading-exponent set of a reduced quadratic basis. -/
def ReducedQuadraticBasisData.exponentSet
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V) :
    Finset (BoundedExponentPair 2) :=
  Finset.univ.image fun i ↦
    formLeadingExponent ((D.basis i).1 : Form 2)
      (fun h ↦ D.basis_ne i (Subtype.ext h))

theorem ReducedQuadraticBasisData.exponentSet_card
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V) :
    D.exponentSet.card = Module.finrank ℝ V := by
  rw [ReducedQuadraticBasisData.exponentSet,
    Finset.card_image_of_injective]
  · simpa using D.index_card
  · intro i j hij
    apply D.pivot_injective
    change MonomialOrder.lex.degree ((i.1 : Form 2).1) =
      MonomialOrder.lex.degree ((j.1 : Form 2).1)
    rw [← D.basis_leading i, ← D.basis_leading j]
    apply Finsupp.ext
    intro k
    have hk := congrArg
      (fun s : BoundedExponentPair 2 ↦ (s.1 k).val) hij
    simpa [formLeadingExponent_val] using hk

theorem ReducedQuadraticBasisData.leading_injective
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V) :
    Function.Injective (fun i ↦
      formLeadingExponent ((D.basis i).1 : Form 2)
        (fun h ↦ D.basis_ne i (Subtype.ext h))) := by
  intro i j hij
  apply D.pivot_injective
  change MonomialOrder.lex.degree ((i.1 : Form 2).1) =
    MonomialOrder.lex.degree ((j.1 : Form 2).1)
  rw [← D.basis_leading i, ← D.basis_leading j]
  apply Finsupp.ext
  intro k
  have hk := congrArg
    (fun s : BoundedExponentPair 2 ↦ (s.1 k).val) hij
  simpa [formLeadingExponent_val] using hk

/-- The monomial shadow of the retained reduced basis embeds in the honest
linear product. -/
theorem ReducedQuadraticBasisData.shadow_le_product
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V) :
    (boundedExponentLinearShadow D.exponentSet).card ≤
      Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) := by
  classical
  let P := submoduleProduct V (⊤ : Submodule ℝ (Form 1))
  have hwitness : ∀ t : boundedExponentLinearShadow D.exponentSet,
      ∃ (f : Form 3) (hf : f ≠ 0), f ∈ P ∧
        formLeadingExponent f hf = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hzx | hy
    · rcases Finset.mem_union.mp hzx with hz | hx
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hz
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
        let q : Form 2 := ((D.basis i).1 : Form 2)
        have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
        let f := formMul q homogenizingLinearForm
        let hf := formMul_homogenizing_ne_zero_degreeTwo hq
        refine ⟨f, hf, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
        calc
          formLeadingExponent f hf =
              boundedExponentHomogenizingSuccessor
                (formLeadingExponent q hq) := by
            simpa [f] using quadraticLeadingExponent_formMul_homogenizing q hq
          _ = boundedExponentHomogenizingSuccessor s := by
            apply congrArg boundedExponentHomogenizingSuccessor
            simpa [ReducedQuadraticBasisData.exponentSet, q] using his
          _ = t.1 := hst
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
        let q : Form 2 := ((D.basis i).1 : Form 2)
        have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
        let f := formMul q (variableLinearForm 0)
        let hf := formMul_variable_ne_zero_degreeTwo hq 0
        refine ⟨f, hf, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
        calc
          formLeadingExponent f hf =
              boundedExponentVariableSuccessor (formLeadingExponent q hq) 0 := by
            simpa [f] using quadraticLeadingExponent_formMul_variable q hq 0
          _ = boundedExponentVariableSuccessor s 0 := by
            apply congrArg (fun z ↦ boundedExponentVariableSuccessor z 0)
            simpa [ReducedQuadraticBasisData.exponentSet, q] using his
          _ = t.1 := hst
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
      let q : Form 2 := ((D.basis i).1 : Form 2)
      have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
      let f := formMul q (variableLinearForm 1)
      let hf := formMul_variable_ne_zero_degreeTwo hq 1
      refine ⟨f, hf, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
      calc
        formLeadingExponent f hf =
            boundedExponentVariableSuccessor (formLeadingExponent q hq) 1 := by
          simpa [f] using quadraticLeadingExponent_formMul_variable q hq 1
        _ = boundedExponentVariableSuccessor s 1 := by
          apply congrArg (fun z ↦ boundedExponentVariableSuccessor z 1)
          simpa [ReducedQuadraticBasisData.exponentSet, q] using his
        _ = t.1 := hst
  choose f hf hmem hlead using hwitness
  have hinj : Function.Injective
      (fun t : boundedExponentLinearShadow D.exponentSet ↦
        MonomialOrder.lex.degree (f t).1) := by
    intro a b hab
    apply Subtype.ext
    rw [← hlead a, ← hlead b]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hab
  have hLI : LinearIndependent ℝ f :=
    linearIndependent_forms_of_injective_lexDegree f hf hinj
  let g : boundedExponentLinearShadow D.exponentSet → P :=
    fun t ↦ ⟨f t, hmem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  calc
    (boundedExponentLinearShadow D.exponentSet).card =
        Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := by
      simpa using (finrank_span_eq_card hLIg).symm
    _ ≤ Module.finrank ℝ P :=
      (Submodule.span ℝ (Set.range g)).finrank_le
    _ = _ := rfl

/-- At equality in the quadratic shadow bound, the leading exponent of every
nonzero element of the honest linear product belongs to the monomial shadow. -/
theorem ReducedQuadraticBasisData.leading_mem_shadow_of_mem_product
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hcard : Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card)
    {f : Form 3} (hf : f ≠ 0)
    (hfP : f ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1))) :
    formLeadingExponent f hf ∈ boundedExponentLinearShadow D.exponentSet := by
  classical
  let P := submoduleProduct V (⊤ : Submodule ℝ (Form 1))
  have hwitness : ∀ t : boundedExponentLinearShadow D.exponentSet,
      ∃ (w : Form 3) (hw : w ≠ 0), w ∈ P ∧
        formLeadingExponent w hw = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hzx | hy
    · rcases Finset.mem_union.mp hzx with hz | hx
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hz
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
        let q : Form 2 := ((D.basis i).1 : Form 2)
        have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
        let w := formMul q homogenizingLinearForm
        let hw := formMul_homogenizing_ne_zero_degreeTwo hq
        refine ⟨w, hw, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
        calc
          formLeadingExponent w hw =
              boundedExponentHomogenizingSuccessor
                (formLeadingExponent q hq) := by
            simpa [w] using quadraticLeadingExponent_formMul_homogenizing q hq
          _ = boundedExponentHomogenizingSuccessor s := by
            apply congrArg boundedExponentHomogenizingSuccessor
            simpa [ReducedQuadraticBasisData.exponentSet, q] using his
          _ = t.1 := hst
      · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
        let q : Form 2 := ((D.basis i).1 : Form 2)
        have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
        let w := formMul q (variableLinearForm 0)
        let hw := formMul_variable_ne_zero_degreeTwo hq 0
        refine ⟨w, hw, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
        calc
          formLeadingExponent w hw =
              boundedExponentVariableSuccessor (formLeadingExponent q hq) 0 := by
            simpa [w] using quadraticLeadingExponent_formMul_variable q hq 0
          _ = boundedExponentVariableSuccessor s 0 := by
            apply congrArg (fun z ↦ boundedExponentVariableSuccessor z 0)
            simpa [ReducedQuadraticBasisData.exponentSet, q] using his
          _ = t.1 := hst
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _hi, his⟩ := Finset.mem_image.mp hs
      let q : Form 2 := ((D.basis i).1 : Form 2)
      have hq : q ≠ 0 := fun h ↦ D.basis_ne i (Subtype.ext h)
      let w := formMul q (variableLinearForm 1)
      let hw := formMul_variable_ne_zero_degreeTwo hq 1
      refine ⟨w, hw, formMul_mem_submoduleProduct (D.basis i).2 (by simp), ?_⟩
      calc
        formLeadingExponent w hw =
            boundedExponentVariableSuccessor (formLeadingExponent q hq) 1 := by
          simpa [w] using quadraticLeadingExponent_formMul_variable q hq 1
        _ = boundedExponentVariableSuccessor s 1 := by
          apply congrArg (fun z ↦ boundedExponentVariableSuccessor z 1)
          simpa [ReducedQuadraticBasisData.exponentSet, q] using his
        _ = t.1 := hst
  choose w hw hwP hwlead using hwitness
  have hinj : Function.Injective
      (fun t : boundedExponentLinearShadow D.exponentSet ↦
        MonomialOrder.lex.degree (w t).1) := by
    intro a b hab
    apply Subtype.ext
    rw [← hwlead a, ← hwlead b]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hab
  have hLI : LinearIndependent ℝ w :=
    linearIndependent_forms_of_injective_lexDegree w hw hinj
  let g : boundedExponentLinearShadow D.exponentSet → P :=
    fun t ↦ ⟨w t, hwP t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ := by
    exact LinearIndependent.span_eq_top_of_card_eq_finrank'
      (K := ℝ) (V := P) (b := g) hLIg
      (by simpa [P] using hcard.symm)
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
  have hactive : (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := hcne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, _hcj, hjdegree⟩ :=
    exists_lexDegree_sum_eq_of_active w hw hinj c hactive
  have hsum : ∑ i, c i • w i = f := by
    have hval := congrArg P.subtype hc
    simpa [g, z] using hval
  rw [hsum] at hjdegree
  have hleading : formLeadingExponent f hf = j.1 := by
    rw [← hwlead j]
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [formLeadingExponent_val, formLeadingExponent_val]
    exact congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) hjdegree
  rw [hleading]
  exact j.2

/-- A scalar multiple of a monomial outside the equality shadow can belong to
the product only with zero scalar. -/
theorem ReducedQuadraticBasisData.scalar_eq_zero_of_smul_mem_product
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hcard : Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card)
    {m : Form 3} (hm : m ≠ 0)
    (houtside : formLeadingExponent m hm ∉
      boundedExponentLinearShadow D.exponentSet)
    (c : ℝ) (hcmem : c • m ∈
      submoduleProduct V (⊤ : Submodule ℝ (Form 1))) : c = 0 := by
  by_contra hc
  have hmem : m ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hs := (submoduleProduct V (⊤ : Submodule ℝ (Form 1))).smul_mem
      c⁻¹ hcmem
    convert hs using 1
    simp [smul_smul, hc]
  exact houtside (D.leading_mem_shadow_of_mem_product hcard hm hmem)

/-- At equality, an honest product element whose coefficients vanish on the
entire finite shadow is zero. -/
theorem ReducedQuadraticBasisData.eq_zero_of_shadow_bounded_coeff_zero
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hcard : Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card)
    {f : Form 3}
    (hfP : f ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)))
    (hcoeff : ∀ e : CubicExponent,
      e ∈ boundedExponentLinearShadow D.exponentSet →
        f.1.coeff (boundedExponentFinsupp e) = 0) : f = 0 := by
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

def quadraticExponent00 : BoundedExponentPair 2 := ⟨![0, 0], by decide⟩
def quadraticExponent01 : BoundedExponentPair 2 := ⟨![0, 1], by decide⟩
def quadraticExponent02 : BoundedExponentPair 2 := ⟨![0, 2], by decide⟩
def quadraticExponent10 : BoundedExponentPair 2 := ⟨![1, 0], by decide⟩
def quadraticExponent11 : BoundedExponentPair 2 := ⟨![1, 1], by decide⟩
def quadraticExponent20 : BoundedExponentPair 2 := ⟨![2, 0], by decide⟩

def quadraticFourEightPivotShapeA00 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent00, quadraticExponent01,
    quadraticExponent02, quadraticExponent11}
def quadraticFourEightPivotShapeA01 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent00, quadraticExponent01,
    quadraticExponent02, quadraticExponent10}
def quadraticFourEightPivotShapeA02 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent00, quadraticExponent10,
    quadraticExponent11, quadraticExponent20}
def quadraticFourEightPivotShapeA03 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent01, quadraticExponent02,
    quadraticExponent11, quadraticExponent20}
def quadraticFourEightPivotShapeA04 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent01, quadraticExponent10,
    quadraticExponent11, quadraticExponent20}
def quadraticFourEightPivotShapeA05 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent02, quadraticExponent10,
    quadraticExponent11, quadraticExponent20}
def quadraticFourEightPivotShapeB00 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent00, quadraticExponent01,
    quadraticExponent10, quadraticExponent11}
def quadraticFourEightPivotShapeB01 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent00, quadraticExponent01,
    quadraticExponent10, quadraticExponent20}
def quadraticFourEightPivotShapeB02 : Finset (BoundedExponentPair 2) :=
  {quadraticExponent01, quadraticExponent02,
    quadraticExponent10, quadraticExponent11}

def QuadraticFourEightPivotShape
    (E : Finset (BoundedExponentPair 2)) : Prop :=
  E = quadraticFourEightPivotShapeA00 ∨
  E = quadraticFourEightPivotShapeA01 ∨
  E = quadraticFourEightPivotShapeA02 ∨
  E = quadraticFourEightPivotShapeA03 ∨
  E = quadraticFourEightPivotShapeA04 ∨
  E = quadraticFourEightPivotShapeA05 ∨
  E = quadraticFourEightPivotShapeB00 ∨
  E = quadraticFourEightPivotShapeB01 ∨
  E = quadraticFourEightPivotShapeB02

def quadraticFourEightPivotShapes :
    Finset (Finset (BoundedExponentPair 2)) :=
  {quadraticFourEightPivotShapeA00, quadraticFourEightPivotShapeA01,
    quadraticFourEightPivotShapeA02, quadraticFourEightPivotShapeA03,
    quadraticFourEightPivotShapeA04, quadraticFourEightPivotShapeA05,
    quadraticFourEightPivotShapeB00, quadraticFourEightPivotShapeB01,
    quadraticFourEightPivotShapeB02}

/-- The complete nine-shape finite classification, grouped into the six
line-block shapes and the three shapes with one overlap coefficient. -/
theorem quadraticFourEightPivotShape_of_card_four_shadow_eight :
    ∀ E : Finset (BoundedExponentPair 2), E.card = 4 →
      (boundedExponentLinearShadow E).card = 8 →
      QuadraticFourEightPivotShape E := by
  have hmem : ∀ E : Finset (BoundedExponentPair 2), E.card = 4 →
      (boundedExponentLinearShadow E).card = 8 →
      E ∈ quadraticFourEightPivotShapes := by
    native_decide
  intro E hE hshadow
  have h := hmem E hE hshadow
  simpa [quadraticFourEightPivotShapes, QuadraticFourEightPivotShape]
    using h

theorem ReducedQuadraticBasisData.hasFourEightPivotShape
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hV : Module.finrank ℝ V = 4)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    QuadraticFourEightPivotShape D.exponentSet := by
  have hcard : D.exponentSet.card = 4 := D.exponentSet_card.trans hV
  have hlower := quadraticFourPivot_firstShadow_card_ge_eight
    D.exponentSet hcard
  have hupper := D.shadow_le_product
  rw [hprod] at hupper
  apply quadraticFourEightPivotShape_of_card_four_shadow_eight
    D.exponentSet hcard
  omega

theorem ReducedQuadraticBasisData.exists_basisIndexOfExponent
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e : BoundedExponentPair 2) (he : e ∈ D.exponentSet) :
    ∃ i : D.index,
      formLeadingExponent ((D.basis i).1 : Form 2)
        (fun h ↦ D.basis_ne i (Subtype.ext h)) = e := by
  rw [ReducedQuadraticBasisData.exponentSet] at he
  obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp he
  exact ⟨i, hie⟩

noncomputable def ReducedQuadraticBasisData.basisIndexOfExponent
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e : BoundedExponentPair 2) (he : e ∈ D.exponentSet) : D.index :=
  Classical.choose (D.exists_basisIndexOfExponent e he)

theorem ReducedQuadraticBasisData.basisIndexOfExponent_spec
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e : BoundedExponentPair 2) (he : e ∈ D.exponentSet) :
    formLeadingExponent
        ((D.basis (D.basisIndexOfExponent e he)).1 : Form 2)
        (fun h ↦ D.basis_ne _ (Subtype.ext h)) = e :=
  Classical.choose_spec (D.exists_basisIndexOfExponent e he)

theorem ReducedQuadraticBasisData.lexDegree_basisIndexOfExponent
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e : BoundedExponentPair 2) (he : e ∈ D.exponentSet) :
    MonomialOrder.lex.degree
        ((D.basis (D.basisIndexOfExponent e he)).1 : Form 2).1 =
      boundedExponentFinsupp e := by
  apply Finsupp.ext
  intro i
  have h := congrArg (fun s : BoundedExponentPair 2 ↦ (s.1 i).val)
    (D.basisIndexOfExponent_spec e he)
  simpa [formLeadingExponent_val] using h

theorem ReducedQuadraticBasisData.coeff_basisIndexOfExponent_self
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e : BoundedExponentPair 2) (he : e ∈ D.exponentSet) :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 2).1.coeff
        (boundedExponentFinsupp e) = 1 := by
  have h := D.reduced (D.basisIndexOfExponent e he)
    (D.basisIndexOfExponent e he)
  rw [← D.basis_leading, D.lexDegree_basisIndexOfExponent e he] at h
  simpa using h

theorem ReducedQuadraticBasisData.coeff_basisIndexOfExponent_of_ne
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e e' : BoundedExponentPair 2)
    (he : e ∈ D.exponentSet) (he' : e' ∈ D.exponentSet)
    (hene : e ≠ e') :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 2).1.coeff
        (boundedExponentFinsupp e') = 0 := by
  have hindex : D.basisIndexOfExponent e he ≠
      D.basisIndexOfExponent e' he' := by
    intro hij
    apply hene
    rw [← D.basisIndexOfExponent_spec e he,
      ← D.basisIndexOfExponent_spec e' he', hij]
  have h := D.reduced (D.basisIndexOfExponent e he)
    (D.basisIndexOfExponent e' he')
  rw [← D.basis_leading,
    D.lexDegree_basisIndexOfExponent e' he'] at h
  simpa [Pi.single_apply, hindex] using h

theorem ReducedQuadraticBasisData.coeff_basisIndexOfExponent_of_lt
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (e e' : BoundedExponentPair 2) (he : e ∈ D.exponentSet)
    (hlt : boundedExponentFinsupp e ≺[MonomialOrder.lex]
      boundedExponentFinsupp e') :
    ((D.basis (D.basisIndexOfExponent e he)).1 : Form 2).1.coeff
        (boundedExponentFinsupp e') = 0 := by
  apply MonomialOrder.lex.coeff_eq_zero_of_lt
  rw [D.lexDegree_basisIndexOfExponent e he]
  exact hlt

theorem ReducedQuadraticBasisData.le_of_basis_mem
    {V W : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hmem : ∀ i, ((D.basis i).1 : Form 2) ∈ W) : V ≤ W := by
  intro f hf
  let z : V := ⟨f, hf⟩
  have hz : z ∈ Submodule.span ℝ (Set.range D.basis) := by
    rw [D.basis_span]
    trivial
  refine Submodule.span_induction
    (p := fun z _hz ↦ ((z.1 : Form 2) ∈ W)) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    exact hmem i
  · exact W.zero_mem
  · intro x y _ _ hx hy
    exact W.add_mem hx hy
  · intro c x _ hx
    exact W.smul_mem c hx

private theorem quadraticExponent00_lt_10 :
    boundedExponentFinsupp quadraticExponent00 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent10 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent00, quadraticExponent10]

private theorem quadraticExponent00_lt_02 :
    boundedExponentFinsupp quadraticExponent00 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent02 := by
  apply boundedExponentFinsupp_lex_lt_of_second
  · norm_num [quadraticExponent00, quadraticExponent02]
  · norm_num [quadraticExponent00, quadraticExponent02]

private theorem quadraticExponent00_lt_20 :
    boundedExponentFinsupp quadraticExponent00 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent20 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent00, quadraticExponent20]

private theorem quadraticExponent01_lt_10 :
    boundedExponentFinsupp quadraticExponent01 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent10 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent01, quadraticExponent10]

private theorem quadraticExponent01_lt_02 :
    boundedExponentFinsupp quadraticExponent01 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent02 := by
  apply boundedExponentFinsupp_lex_lt_of_second
  · norm_num [quadraticExponent01, quadraticExponent02]
  · norm_num [quadraticExponent01, quadraticExponent02]

private theorem quadraticExponent01_lt_20 :
    boundedExponentFinsupp quadraticExponent01 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent20 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent01, quadraticExponent20]

private theorem quadraticExponent02_lt_10 :
    boundedExponentFinsupp quadraticExponent02 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent10 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent02, quadraticExponent10]

private theorem quadraticExponent02_lt_20 :
    boundedExponentFinsupp quadraticExponent02 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent20 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent02, quadraticExponent20]

private theorem quadraticExponent11_lt_20 :
    boundedExponentFinsupp quadraticExponent11 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent20 := by
  apply boundedExponentFinsupp_lex_lt_of_first
  norm_num [quadraticExponent11, quadraticExponent20]

private theorem quadraticExponent10_lt_11 :
    boundedExponentFinsupp quadraticExponent10 ≺[MonomialOrder.lex]
      boundedExponentFinsupp quadraticExponent11 := by
  apply boundedExponentFinsupp_lex_lt_of_second
  · norm_num [quadraticExponent10, quadraticExponent11]
  · norm_num [quadraticExponent10, quadraticExponent11]

theorem quadraticExponent_cases : ∀ e : BoundedExponentPair 2,
    e = quadraticExponent00 ∨ e = quadraticExponent01 ∨
      e = quadraticExponent02 ∨ e = quadraticExponent10 ∨
      e = quadraticExponent11 ∨ e = quadraticExponent20 := by
  native_decide

/-- First orbit of four-pivot `4,8` equality spaces. -/
def quadraticFourEightNormalFormA
    (e x y : Form 1) (a : ℝ) : Fin 4 → Form 2 :=
  ![formMul e e, formMul e y, formMul y y,
    formMul x y + a • formMul x e]

/-- Second orbit after the shadow-equality coefficient has vanished. -/
def quadraticFourEightNormalFormB
    (e x y : Form 1) (a : ℝ) : Fin 4 → Form 2 :=
  ![formMul e e, formMul e y, formMul e x,
    formMul x y + a • formMul y y]

@[simp] private theorem boundedExponentFinsupp_quadratic00 :
    boundedExponentFinsupp quadraticExponent00 = 0 := by
  ext i
  fin_cases i <;> simp [quadraticExponent00]

@[simp] private theorem boundedExponentFinsupp_quadratic01 :
    boundedExponentFinsupp quadraticExponent01 = Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp [quadraticExponent01]

@[simp] private theorem boundedExponentFinsupp_quadratic02 :
    boundedExponentFinsupp quadraticExponent02 = Finsupp.single 1 2 := by
  ext i
  fin_cases i <;> simp [quadraticExponent02]

@[simp] private theorem boundedExponentFinsupp_quadratic10 :
    boundedExponentFinsupp quadraticExponent10 = Finsupp.single 0 1 := by
  ext i
  fin_cases i <;> simp [quadraticExponent10]

@[simp] private theorem boundedExponentFinsupp_quadratic11 :
    boundedExponentFinsupp quadraticExponent11 =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp [quadraticExponent11]

@[simp] private theorem boundedExponentFinsupp_quadratic20 :
    boundedExponentFinsupp quadraticExponent20 = Finsupp.single 0 2 := by
  ext i
  fin_cases i <;> simp [quadraticExponent20]

private theorem coeff_standardQuadraticMonomials
    (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent00 then 1 else 0) ∧
    (formMul homogenizingLinearForm (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent01 then 1 else 0) ∧
    (formMul (variableLinearForm 1) (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent02 then 1 else 0) ∧
    (formMul (variableLinearForm 0) homogenizingLinearForm).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent10 then 1 else 0) ∧
    (formMul (variableLinearForm 0) (variableLinearForm 1)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent11 then 1 else 0) ∧
    (formMul (variableLinearForm 0) (variableLinearForm 0)).1.coeff
        (boundedExponentFinsupp s) = (if s = quadraticExponent20 then 1 else 0) := by
  rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [formMul, homogenizingLinearForm, variableLinearForm,
      MvPolynomial.coeff_one, MvPolynomial.coeff_X',
      MvPolynomial.coeff_X_mul', quadraticExponent00,
      quadraticExponent01, quadraticExponent02, quadraticExponent10,
      quadraticExponent11, quadraticExponent20, Finsupp.ext_iff]

@[simp] private theorem coeff_standard_z2 (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm homogenizingLinearForm).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent00 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).1
@[simp] private theorem coeff_standard_zy (s : BoundedExponentPair 2) :
    (formMul homogenizingLinearForm (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent01 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).2.1
@[simp] private theorem coeff_standard_y2 (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 1) (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent02 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).2.2.1
@[simp] private theorem coeff_standard_xz (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) homogenizingLinearForm).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent10 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).2.2.2.1
@[simp] private theorem coeff_standard_xy (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) (variableLinearForm 1)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent11 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).2.2.2.2.1
@[simp] private theorem coeff_standard_x2 (s : BoundedExponentPair 2) :
    (formMul (variableLinearForm 0) (variableLinearForm 0)).1.coeff
      (boundedExponentFinsupp s) = if s = quadraticExponent20 then 1 else 0 :=
  (coeff_standardQuadraticMonomials s).2.2.2.2.2

private def cubicMonomialZ3 : Form 3 :=
  formMul (formMul homogenizingLinearForm homogenizingLinearForm)
    homogenizingLinearForm

private def cubicMonomialXZ2 : Form 3 :=
  formMul (formMul (variableLinearForm 0) homogenizingLinearForm)
    homogenizingLinearForm

private def cubicMonomialY3 : Form 3 :=
  formMul (formMul (variableLinearForm 1) (variableLinearForm 1))
    (variableLinearForm 1)

private def cubicMonomialZ2Y : Form 3 :=
  formMul (formMul homogenizingLinearForm homogenizingLinearForm)
    (variableLinearForm 1)

private def cubicMonomialZY2 : Form 3 :=
  formMul (formMul (variableLinearForm 1) (variableLinearForm 1))
    homogenizingLinearForm

private theorem cubicMonomialZ3_ne : cubicMonomialZ3 ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  simp [cubicMonomialZ3, formMul, homogenizingLinearForm] at hv

private theorem cubicMonomialXZ2_ne : cubicMonomialXZ2 ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  simp [cubicMonomialXZ2, formMul, homogenizingLinearForm,
    variableLinearForm] at hv

private theorem cubicMonomialY3_ne : cubicMonomialY3 ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  simp [cubicMonomialY3, formMul, variableLinearForm] at hv

private theorem formLeadingExponent_cubicMonomialZ3 :
    formLeadingExponent cubicMonomialZ3 cubicMonomialZ3_ne =
      cubicExponent00 := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val]
  fin_cases i <;>
    simp [cubicMonomialZ3, formMul, homogenizingLinearForm,
      cubicExponent00]

private theorem formLeadingExponent_cubicMonomialXZ2 :
    formLeadingExponent cubicMonomialXZ2 cubicMonomialXZ2_ne =
      cubicExponent10 := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val]
  fin_cases i <;>
    simp [cubicMonomialXZ2, formMul, homogenizingLinearForm,
      variableLinearForm, cubicExponent10, MonomialOrder.degree_X]

private theorem formLeadingExponent_cubicMonomialY3 :
    formLeadingExponent cubicMonomialY3 cubicMonomialY3_ne =
      cubicExponent03 := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val]
  change MonomialOrder.lex.degree
    (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 1 *
      MvPolynomial.X 1) i = _
  rw [MonomialOrder.lex.degree_mul
      (mul_ne_zero (MvPolynomial.X_ne_zero (R := ℝ) 1)
        (MvPolynomial.X_ne_zero (R := ℝ) 1))
      (MvPolynomial.X_ne_zero (R := ℝ) 1),
    MonomialOrder.lex.degree_mul
      (MvPolynomial.X_ne_zero (R := ℝ) 1)
      (MvPolynomial.X_ne_zero (R := ℝ) 1), MonomialOrder.degree_X]
  fin_cases i <;> simp [cubicExponent03]

private theorem boundedExponentFinsupp_injective_fixedDegree {k : ℕ} :
    Function.Injective (boundedExponentFinsupp : BoundedExponentPair k → Fin 2 →₀ ℕ) := by
  intro e e' h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) h
  simpa only [boundedExponentFinsupp_apply] using hi

private theorem boundedExponentFinsupp_cubic00_zero :
    boundedExponentFinsupp cubicExponent00 = 0 := by
  ext i
  fin_cases i <;> simp [cubicExponent00]

private theorem boundedExponentFinsupp_cubic10_single :
    boundedExponentFinsupp cubicExponent10 = Finsupp.single 0 1 := by
  ext i
  fin_cases i <;> simp [cubicExponent10]

private theorem boundedExponentFinsupp_cubic03_single :
    boundedExponentFinsupp cubicExponent03 = Finsupp.single 1 3 := by
  ext i
  fin_cases i <;> simp [cubicExponent03]

private theorem boundedExponentFinsupp_cubic01_single :
    boundedExponentFinsupp cubicExponent01 = Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp [cubicExponent01]

private theorem boundedExponentFinsupp_cubic02_single :
    boundedExponentFinsupp cubicExponent02 = Finsupp.single 1 2 := by
  ext i
  fin_cases i <;> simp [cubicExponent02]

@[simp] private theorem coeff_cubicMonomialZ3 (e : CubicExponent) :
    cubicMonomialZ3.1.coeff (boundedExponentFinsupp e) =
      if e = cubicExponent00 then 1 else 0 := by
  by_cases he : e = cubicExponent00
  · subst e
    rw [boundedExponentFinsupp_cubic00_zero]
    simp [cubicMonomialZ3, formMul, homogenizingLinearForm]
  · have hne : boundedExponentFinsupp e ≠ 0 := by
      intro h
      apply he
      apply boundedExponentFinsupp_injective_fixedDegree
      rw [h, boundedExponentFinsupp_cubic00_zero]
    rw [if_neg he]
    have hm : cubicMonomialZ3.1 = (1 : MvPolynomial (Fin 2) ℝ) := by
      simp [cubicMonomialZ3, formMul, homogenizingLinearForm]
    rw [hm]
    rw [MvPolynomial.coeff_one, if_neg hne.symm]

@[simp] private theorem coeff_cubicMonomialXZ2 (e : CubicExponent) :
    cubicMonomialXZ2.1.coeff (boundedExponentFinsupp e) =
      if e = cubicExponent10 then 1 else 0 := by
  by_cases he : e = cubicExponent10
  · subst e
    rw [boundedExponentFinsupp_cubic10_single]
    simp [cubicMonomialXZ2, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.coeff_X']
  · have hne : boundedExponentFinsupp e ≠ Finsupp.single 0 1 := by
      intro h
      apply he
      apply boundedExponentFinsupp_injective_fixedDegree
      rw [h, boundedExponentFinsupp_cubic10_single]
    simp [cubicMonomialXZ2, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.coeff_X', he, hne.symm]

@[simp] private theorem coeff_cubicMonomialY3 (e : CubicExponent) :
    cubicMonomialY3.1.coeff (boundedExponentFinsupp e) =
      if e = cubicExponent03 then 1 else 0 := by
  have hm : cubicMonomialY3.1 =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 3) 1 := by
    simp [cubicMonomialY3, formMul, variableLinearForm,
      ← MvPolynomial.X_pow_eq_monomial]
    ring
  rw [hm, MvPolynomial.coeff_monomial]
  by_cases he : e = cubicExponent03
  · subst e
    rw [boundedExponentFinsupp_cubic03_single]
    simp
  · have hne : boundedExponentFinsupp e ≠ Finsupp.single 1 3 := by
      intro h
      apply he
      apply boundedExponentFinsupp_injective_fixedDegree
      rw [h, boundedExponentFinsupp_cubic03_single]
    simp [he, hne.symm]

@[simp] private theorem coeff_cubicMonomialZ2Y (e : CubicExponent) :
    cubicMonomialZ2Y.1.coeff (boundedExponentFinsupp e) =
      if e = cubicExponent01 then 1 else 0 := by
  by_cases he : e = cubicExponent01
  · subst e
    rw [boundedExponentFinsupp_cubic01_single]
    simp [cubicMonomialZ2Y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.coeff_X']
  · have hne : boundedExponentFinsupp e ≠ Finsupp.single 1 1 := by
      intro h
      apply he
      apply boundedExponentFinsupp_injective_fixedDegree
      rw [h, boundedExponentFinsupp_cubic01_single]
    simp [cubicMonomialZ2Y, formMul, homogenizingLinearForm,
      variableLinearForm, MvPolynomial.coeff_X', he, hne.symm]

@[simp] private theorem coeff_cubicMonomialZY2 (e : CubicExponent) :
    cubicMonomialZY2.1.coeff (boundedExponentFinsupp e) =
      if e = cubicExponent02 then 1 else 0 := by
  have hm : cubicMonomialZY2.1 =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) 1 := by
    simp [cubicMonomialZY2, formMul, homogenizingLinearForm,
      variableLinearForm, ← MvPolynomial.X_pow_eq_monomial]
    ring
  rw [hm, MvPolynomial.coeff_monomial]
  by_cases he : e = cubicExponent02
  · subst e; rw [boundedExponentFinsupp_cubic02_single]; simp
  · have hne : boundedExponentFinsupp e ≠ Finsupp.single 1 2 := by
      intro h; apply he; apply boundedExponentFinsupp_injective_fixedDegree
      rw [h, boundedExponentFinsupp_cubic02_single]
    simp [he, hne.symm]

/-- The representative of the six-shape orbit is the first displayed
normal form. -/
theorem ReducedQuadraticBasisData.span_eq_normalFormA_of_shapeA00
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA00) :
    ∃ a : ℝ, V = Submodule.span ℝ
      (Set.range (quadraticFourEightNormalFormA
        homogenizingLinearForm (variableLinearForm 0)
        (variableLinearForm 1) a)) := by
  have he00 : quadraticExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : quadraticExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q00 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2)
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q02 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let a : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent10)
  have hq00 : q00 = formMul homogenizingLinearForm homogenizingLinearForm := by
    dsimp [q00]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_z2]
    · simpa only [if_pos rfl] using
        D.coeff_basisIndexOfExponent_self quadraticExponent00 he00
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent01
          he00 he01 (by native_decide)
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent02
          he00 he02 (by native_decide)
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent10
          he00 quadraticExponent00_lt_10
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent11
          he00 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent20
          he00 quadraticExponent00_lt_20
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) := by
    dsimp [q01]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_zy]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent00 he01 he00 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent01 he01
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent02 he01 he02 (by native_decide)
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent10 he01 quadraticExponent01_lt_10
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent11 he01 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent20 he01 quadraticExponent01_lt_20
  have hq02 : q02 = formMul (variableLinearForm 1) (variableLinearForm 1) := by
    dsimp [q02]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_y2]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent02 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent02 quadraticExponent00 he02 he00 (by native_decide)
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent02 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent02 quadraticExponent01 he02 he01 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent02 he02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent02 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent02 quadraticExponent10 he02 quadraticExponent02_lt_10
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent02 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent02 quadraticExponent11 he02 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent02 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent02 quadraticExponent20 he02 quadraticExponent02_lt_20
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      a • formMul (variableLinearForm 0) homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he00 (by native_decide),
        (coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he01 (by native_decide),
        (coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [quadraticExponent01, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he02 (by native_decide),
        (coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [(coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [a, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11,
        (coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he11 quadraticExponent11_lt_20,
        (coeff_standardQuadraticMonomials _).2.2.2.2.1,
        (coeff_standardQuadraticMonomials _).2.2.2.1]
      simp [quadraticExponent10, quadraticExponent11, quadraticExponent20]
  let W := Submodule.span ℝ (Set.range (quadraticFourEightNormalFormA
    homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) a))
  refine ⟨a, le_antisymm ?_ ?_⟩
  · apply D.le_of_basis_mem
    intro i
    let ei := formLeadingExponent ((D.basis i).1 : Form 2)
      (fun h ↦ D.basis_ne i (Subtype.ext h))
    have hei : ei ∈ D.exponentSet := by
      rw [ReducedQuadraticBasisData.exponentSet]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have heicases : ei = quadraticExponent00 ∨ ei = quadraticExponent01 ∨
        ei = quadraticExponent02 ∨ ei = quadraticExponent11 := by
      rw [hshape] at hei
      simpa [quadraticFourEightPivotShapeA00] using hei
    rcases heicases with hei | hei | hei | hei
    · have hi : i = D.basisIndexOfExponent quadraticExponent00 he00 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q00 by rfl, hq00]
      exact Submodule.subset_span ⟨0, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent01 he01 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q01 by rfl, hq01]
      exact Submodule.subset_span ⟨1, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent02 he02 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q02 by rfl, hq02]
      exact Submodule.subset_span ⟨2, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent11 he11 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q11 by rfl, hq11]
      exact Submodule.subset_span ⟨3, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [quadraticFourEightNormalFormA]
      rw [← hq00]
      exact (D.basis _).2
    · simp only [quadraticFourEightNormalFormA]
      rw [← hq01]
      exact (D.basis _).2
    · simp [quadraticFourEightNormalFormA]
      rw [← hq02]
      exact (D.basis _).2
    · simp [quadraticFourEightNormalFormA]
      rw [← hq11]
      exact (D.basis _).2

/-- The representative of the three overlap shapes is the second normal form;
the apparent `y²` coefficient in the `xz` row vanishes because the honest
linear product has the minimal dimension eight. -/
theorem ReducedQuadraticBasisData.span_eq_normalFormB_of_shapeB00
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeB00)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ a : ℝ, V = Submodule.span ℝ
      (Set.range (quadraticFourEightNormalFormB
        homogenizingLinearForm (variableLinearForm 0)
        (variableLinearForm 1) a)) := by
  have he00 : quadraticExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q00 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2)
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp quadraticExponent02)
  let a : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent02)
  have hq00 : q00 = formMul homogenizingLinearForm homogenizingLinearForm := by
    dsimp [q00]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_z2]
    · simpa only [if_pos rfl] using
        D.coeff_basisIndexOfExponent_self quadraticExponent00 he00
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent01 he00 he01 (by native_decide)
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent02 he00 quadraticExponent00_lt_02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent10 he00 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent11 he00 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent20 he00 quadraticExponent00_lt_20
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) := by
    dsimp [q01]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_zy]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent00 he01 he00 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent01 he01
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent02 he01 quadraticExponent01_lt_02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent10 he01 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent11 he01 he11 (by native_decide)
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent20 he01 quadraticExponent01_lt_20
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
      b • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he00 (by native_decide),
        coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he01 (by native_decide),
        coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [coeff_standard_xz, coeff_standard_y2]
      simp [b, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10,
        coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he11 (by native_decide),
        coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he10
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)),
        coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      a • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he00 (by native_decide),
        coeff_standard_xy, coeff_standard_y2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he01 (by native_decide),
        coeff_standard_xy, coeff_standard_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [coeff_standard_xy, coeff_standard_y2]
      simp [a, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he10 (by native_decide),
        coeff_standard_xy, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11,
        coeff_standard_xy, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he11 quadraticExponent11_lt_20,
        coeff_standard_xy, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent11, quadraticExponent20]
  have hb : b = 0 := by
    by_contra hb0
    let y2 := formMul (variableLinearForm 1) (variableLinearForm 1)
    have hy2 : y2 ≠ 0 := by
      intro hy
      have hc := congrArg
        (MvPolynomial.coeff (boundedExponentFinsupp quadraticExponent02))
        (congrArg Subtype.val hy)
      have hone := coeff_standard_y2 quadraticExponent02
      rw [show (y2.1.coeff (boundedExponentFinsupp quadraticExponent02)) = 1 by
        simpa [y2] using hone] at hc
      norm_num at hc
    let y3 := formMul y2 (variableLinearForm 1)
    have hy3 : y3 ≠ 0 := formMul_variable_ne_zero_degreeTwo hy2 1
    have hby3 : b • y3 =
        formMul q10 (variableLinearForm 1) -
          formMul q01 (variableLinearForm 0) := by
      rw [hq10, hq01]
      apply Subtype.ext
      simp [y3, y2, formMul, variableLinearForm,
        homogenizingLinearForm, MvPolynomial.smul_eq_C_mul]
      ring
    have hby3P : b • y3 ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hby3]
      exact Submodule.sub_mem _
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
    have hy3P : y3 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      have hs := (submoduleProduct V (⊤ : Submodule ℝ (Form 1))).smul_mem
        b⁻¹ hby3P
      convert hs using 1
      simp [smul_smul, hb0]
    have hcard : Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
        (boundedExponentLinearShadow D.exponentSet).card := by
      rw [hprod, hshape]
      native_decide
    have hleadmem := D.leading_mem_shadow_of_mem_product hcard hy3 hy3P
    have hlead2 : formLeadingExponent y2 hy2 = quadraticExponent02 := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      rw [formLeadingExponent_val]
      change MonomialOrder.lex.degree
          ((MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X 1) i = _
      rw [MonomialOrder.lex.degree_mul
        (MvPolynomial.X_ne_zero (R := ℝ) 1)
        (MvPolynomial.X_ne_zero (R := ℝ) 1), MonomialOrder.degree_X]
      fin_cases i <;> simp [quadraticExponent02]
    have hlead3 : formLeadingExponent y3 hy3 = cubicExponent03 := by
      calc
        formLeadingExponent y3 hy3 =
            boundedExponentVariableSuccessor (formLeadingExponent y2 hy2) 1 := by
          exact quadraticLeadingExponent_formMul_variable y2 hy2 1
        _ = cubicExponent03 := by rw [hlead2]; native_decide
    rw [hlead3, hshape] at hleadmem
    have hnot : cubicExponent03 ∉
        boundedExponentLinearShadow quadraticFourEightPivotShapeB00 := by
      native_decide
    exact hnot hleadmem
  rw [hb] at hq10
  simp only [zero_smul, add_zero] at hq10
  have hq10' : q10 = formMul homogenizingLinearForm (variableLinearForm 0) := by
    rw [hq10]
    apply Subtype.ext
    simp [formMul, homogenizingLinearForm, variableLinearForm]
  let W := Submodule.span ℝ (Set.range (quadraticFourEightNormalFormB
    homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) a))
  refine ⟨a, le_antisymm ?_ ?_⟩
  · apply D.le_of_basis_mem
    intro i
    let ei := formLeadingExponent ((D.basis i).1 : Form 2)
      (fun h ↦ D.basis_ne i (Subtype.ext h))
    have hei : ei ∈ D.exponentSet := by
      rw [ReducedQuadraticBasisData.exponentSet]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have heicases : ei = quadraticExponent00 ∨ ei = quadraticExponent01 ∨
        ei = quadraticExponent10 ∨ ei = quadraticExponent11 := by
      rw [hshape] at hei
      simpa [quadraticFourEightPivotShapeB00] using hei
    rcases heicases with hei | hei | hei | hei
    · have hi : i = D.basisIndexOfExponent quadraticExponent00 he00 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q00 by rfl, hq00]
      exact Submodule.subset_span ⟨0, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent01 he01 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q01 by rfl, hq01]
      exact Submodule.subset_span ⟨1, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent10 he10 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q10 by rfl, hq10']
      exact Submodule.subset_span ⟨2, rfl⟩
    · have hi : i = D.basisIndexOfExponent quadraticExponent11 he11 := by
        apply D.leading_injective
        change ei = formLeadingExponent
          ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2) _
        rw [D.basisIndexOfExponent_spec]
        exact hei
      rw [hi, show ((D.basis _).1 : Form 2) = q11 by rfl, hq11]
      exact Submodule.subset_span ⟨3, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [quadraticFourEightNormalFormB]
      rw [← hq00]
      exact (D.basis _).2
    · simp only [quadraticFourEightNormalFormB]
      rw [← hq01]
      exact (D.basis _).2
    · simp only [quadraticFourEightNormalFormB]
      rw [← hq10']
      exact (D.basis _).2
    · simp only [quadraticFourEightNormalFormB]
      rw [← hq11]
      exact (D.basis _).2

theorem standardLinearFrame_linearIndependent :
    LinearIndependent ℝ
      (![homogenizingLinearForm, variableLinearForm 0,
        variableLinearForm 1] : Fin 3 → Form 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hp := congrArg Subtype.val hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Submodule.coe_add, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    at hp
  fin_cases i
  · have h := congrArg (MvPolynomial.coeff (0 : Fin 2 →₀ ℕ)) hp
    simpa [homogenizingLinearForm, variableLinearForm,
      MvPolynomial.coeff_X', Finsupp.ext_iff] using h
  · have h := congrArg
      (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) hp
    simpa [homogenizingLinearForm, variableLinearForm,
      MvPolynomial.coeff_X', Finsupp.ext_iff] using h
  · have h := congrArg
      (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) hp
    simpa [homogenizingLinearForm, variableLinearForm,
      MvPolynomial.coeff_X', Finsupp.ext_iff] using h

private theorem formMul_mem_span_quadraticNormalForm_of_basis
    (e x y n : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (v : Fin 4 → Form 2)
    (he : formMul n e ∈ Submodule.span ℝ (Set.range v))
    (hx : formMul n x ∈ Submodule.span ℝ (Set.range v))
    (hy : formMul n y ∈ Submodule.span ℝ (Set.range v)) :
    linearFactorQuadrics n ≤ Submodule.span ℝ (Set.range v) := by
  rintro _ ⟨s, rfl⟩
  have htop : Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hbase.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hs : s ∈ Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) := by
    rw [htop]
    trivial
  refine Submodule.span_induction
    (p := fun (s : Form 1) _hs ↦ formMul n s ∈
      Submodule.span ℝ (Set.range v)) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact he
    · exact hx
    · exact hy
  · simp
  · intro p q _hp _hq hp hq
    rw [formMul_add_right]
    exact Submodule.add_mem _ hp hq
  · intro c p _hp hp
    rw [formMul_smul_right]
    exact Submodule.smul_mem _ c hp

theorem linearFactorQuadrics_le_of_basis_products_mem
    (W : Submodule ℝ (Form 2)) (e x y n : Form 1)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1))
    (he : formMul n e ∈ W) (hx : formMul n x ∈ W)
    (hy : formMul n y ∈ W) :
    linearFactorQuadrics n ≤ W := by
  rintro _ ⟨s, rfl⟩
  have htop : Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hbase.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  have hs : s ∈ Submodule.span ℝ
      (Set.range (![e, x, y] : Fin 3 → Form 1)) := by
    rw [htop]
    trivial
  refine Submodule.span_induction
    (p := fun (s : Form 1) _hs ↦ formMul n s ∈ W) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact he
    · exact hx
    · exact hy
  · simp
  · intro p q _hp _hq hp hq
    rw [formMul_add_right]
    exact W.add_mem hp hq
  · intro c p _hp hp
    rw [formMul_smul_right]
    exact W.smul_mem c hp

/-- The rigid consecutive-pivot shape already contains the monomial line
block `z S₁`; no equality-case coefficient cancellation is needed. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA01
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA01) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he00 : quadraticExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : quadraticExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q00 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2)
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  have hq00 : q00 = formMul homogenizingLinearForm homogenizingLinearForm := by
    dsimp [q00]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_z2]
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent00 he00
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent01 he00 he01 (by native_decide)
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent02 he00 he02 (by native_decide)
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent10 he00 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent11 he00
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent20 he00 quadraticExponent00_lt_20
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) := by
    dsimp [q01]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_zy]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent00 he01 he00 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent01 he01
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent02 he01 he02 (by native_decide)
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent10 he01 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent11 he01
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent20 he01 quadraticExponent01_lt_20
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm := by
    dsimp [q10]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_xz]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent10 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent10 quadraticExponent00 he10 he00 (by native_decide)
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent10 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent10 quadraticExponent01 he10 he01 (by native_decide)
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent10 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent10 quadraticExponent02 he10 he02 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent10 he10
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent10 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent10 quadraticExponent11 he10 quadraticExponent10_lt_11
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent10 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent10 quadraticExponent20 he10
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
  refine ⟨homogenizingLinearForm, homogenizingLinearForm_ne_zero, ?_⟩
  apply linearFactorQuadrics_le_of_basis_products_mem V
    homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1)
    homogenizingLinearForm standardLinearFrame_linearIndependent
  · rw [← hq00]
    exact (D.basis _).2
  · have hmem : q10 ∈ V := (D.basis _).2
    rw [hq10] at hmem
    convert hmem using 1
    apply Subtype.ext
    exact mul_comm _ _
  · rw [← hq01]
    exact (D.basis _).2

/-- The opposite first-orbit chart.  Two reduced S-polynomials force the
three displayed rows to be the multiples of `y + a z`. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA03
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA03)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : quadraticExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : quadraticExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q02 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let a : ℝ := q01.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let b : ℝ := q02.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let c : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let d : ℝ := q11.1.coeff (boundedExponentFinsupp quadraticExponent10)
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) +
      a • formMul homogenizingLinearForm homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_zy, coeff_standard_z2]; simp [a, quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_self _ he01, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he02 (by native_decide), coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01 quadraticExponent01_lt_10, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he11 (by native_decide), coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he20 (by native_decide), coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent20]
  have hq02 : q02 = formMul (variableLinearForm 1) (variableLinearForm 1) +
      b • formMul homogenizingLinearForm homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_y2, coeff_standard_z2]; simp [b, quadraticExponent00, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he02 he01 (by native_decide), coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_self _ he02, coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 quadraticExponent02_lt_10, coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he02 he11 (by native_decide), coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he02 he20 (by native_decide), coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      c • formMul homogenizingLinearForm homogenizingLinearForm +
      d • formMul (variableLinearForm 0) homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [c, quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he01 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he02 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [d, quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11, coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he20 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_xz]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent11, quadraticExponent20]
  have hcard : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card := by
    rw [hprod, hshape]
    native_decide
  have hab : b = -(a * a) := by
    have hrel : (-(b + a * a)) • cubicMonomialZ3 =
        formMul q01 (variableLinearForm 1) -
          formMul q02 homogenizingLinearForm -
          a • formMul q01 homogenizingLinearForm := by
      rw [hq01, hq02]
      apply Subtype.ext
      simp [cubicMonomialZ3, formMul, homogenizingLinearForm,
        variableLinearForm, MvPolynomial.smul_eq_C_mul]
      ring
    have hmem : (-(b + a * a)) • cubicMonomialZ3 ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hrel]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
        (Submodule.smul_mem _ a
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
    have hout : formLeadingExponent cubicMonomialZ3 cubicMonomialZ3_ne ∉
        boundedExponentLinearShadow D.exponentSet := by
      rw [formLeadingExponent_cubicMonomialZ3, hshape]
      native_decide
    have hz := D.scalar_eq_zero_of_smul_mem_product hcard
      cubicMonomialZ3_ne hout (-(b + a * a)) hmem
    linarith
  let f : Form 3 := (a - d) • cubicMonomialXZ2 - c • cubicMonomialZ3
  have hfmem : f ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hrel : f = formMul q01 (variableLinearForm 0) -
        formMul q11 homogenizingLinearForm := by
      rw [hq01, hq11]
      apply Subtype.ext
      simp [f, cubicMonomialZ3, cubicMonomialXZ2, formMul,
        homogenizingLinearForm, variableLinearForm,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hrel]
    exact Submodule.sub_mem _
      (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
      (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
  have hfzero : f = 0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hfmem
    intro e he
    rw [hshape] at he
    have hne00 : e ≠ cubicExponent00 := by
      intro h
      subst e
      have hnot : cubicExponent00 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA03 := by
        native_decide
      exact hnot he
    have hne10 : e ≠ cubicExponent10 := by
      intro h
      subst e
      have hnot : cubicExponent10 ∉
          boundedExponentLinearShadow quadraticFourEightPivotShapeA03 := by
        native_decide
      exact hnot he
    simp [f, hne00, hne10]
  have had : d = a := by
    have hx := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent10))
      (congrArg Subtype.val hfzero)
    have hne : cubicExponent10 ≠ cubicExponent00 := by native_decide
    simp [f, hne] at hx
    linarith
  have hc : c = 0 := by
    have hz := congrArg
      (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent00))
      (congrArg Subtype.val hfzero)
    have hne : cubicExponent00 ≠ cubicExponent10 := by native_decide
    simp [f, hne] at hz
    linarith
  let n := variableLinearForm 1 + a • homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hrel : a • homogenizingLinearForm + variableLinearForm 1 = 0 := by
      simpa [n, add_comm] using hn
    have hcoeff := Fintype.linearIndependent_iff.mp
      standardLinearFrame_linearIndependent ![a, 0, 1] (by
        simpa [Fin.sum_univ_three] using hrel)
    have hz := hcoeff (2 : Fin 3)
    simp at hz
  · apply linearFactorQuadrics_le_of_basis_products_mem V
      homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1)
      n standardLinearFrame_linearIndependent
    · have hmem : q01 ∈ V := (D.basis _).2
      rw [hq01] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have hmem : q11 ∈ V := (D.basis _).2
      rw [hq11, had, hc] at hmem
      simp only [zero_smul, add_zero] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have h01 : q01 ∈ V := (D.basis _).2
      have h02 : q02 ∈ V := (D.basis _).2
      have hm := V.add_mem h02 (V.smul_mem a h01)
      rw [hq01, hq02, hab] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring

/-- The second rigid chart contains `z S₁`; its only possible lower-tail
coefficient is killed by the missing `y³` shadow monomial. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeB01
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeB01)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he00 : quadraticExponent00 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : quadraticExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q00 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent00 he00)).1 : Form 2)
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let b : ℝ := q10.1.coeff (boundedExponentFinsupp quadraticExponent02)
  have hq00 : q00 = formMul homogenizingLinearForm homogenizingLinearForm := by
    dsimp [q00]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_z2]
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent00 he00
    · simpa only [if_neg (show quadraticExponent01 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent01 he00 he01 (by native_decide)
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent02 he00 quadraticExponent00_lt_02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent10 he00 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent00 quadraticExponent11 he00
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent00 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent00 quadraticExponent20 he00 he20 (by native_decide)
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) := by
    dsimp [q01]
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [coeff_standard_zy]
    · simpa only [if_neg (show quadraticExponent00 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent00 he01 he00 (by native_decide)
    · simpa only [if_pos rfl] using D.coeff_basisIndexOfExponent_self quadraticExponent01 he01
    · simpa only [if_neg (show quadraticExponent02 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent02 he01 quadraticExponent01_lt_02
    · simpa only [if_neg (show quadraticExponent10 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent10 he01 he10 (by native_decide)
    · simpa only [if_neg (show quadraticExponent11 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_lt quadraticExponent01 quadraticExponent11 he01
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide))
    · simpa only [if_neg (show quadraticExponent20 ≠ quadraticExponent01 by native_decide)] using
        D.coeff_basisIndexOfExponent_of_ne quadraticExponent01 quadraticExponent20 he01 he20 (by native_decide)
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
      b • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he00 (by native_decide), coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he01 (by native_decide), coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [coeff_standard_xz, coeff_standard_y2]
      simp [b, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10, coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he10 quadraticExponent10_lt_11, coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he20 (by native_decide), coeff_standard_xz, coeff_standard_y2]
      simp [quadraticExponent02, quadraticExponent10, quadraticExponent20]
  have hcard : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card := by
    rw [hprod, hshape]
    native_decide
  have hb : b = 0 := by
    have hrel : b • cubicMonomialY3 =
        formMul q10 (variableLinearForm 1) -
          formMul q01 (variableLinearForm 0) := by
      rw [hq10, hq01]
      apply Subtype.ext
      simp [cubicMonomialY3, formMul, homogenizingLinearForm,
        variableLinearForm, MvPolynomial.smul_eq_C_mul]
      ring
    have hmem : b • cubicMonomialY3 ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hrel]
      exact Submodule.sub_mem _
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
    have hout : formLeadingExponent cubicMonomialY3 cubicMonomialY3_ne ∉
        boundedExponentLinearShadow D.exponentSet := by
      rw [formLeadingExponent_cubicMonomialY3, hshape]
      native_decide
    exact D.scalar_eq_zero_of_smul_mem_product hcard
      cubicMonomialY3_ne hout b hmem
  rw [hb] at hq10
  simp only [zero_smul, add_zero] at hq10
  refine ⟨homogenizingLinearForm, homogenizingLinearForm_ne_zero, ?_⟩
  apply linearFactorQuadrics_le_of_basis_products_mem V
    homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1)
    homogenizingLinearForm standardLinearFrame_linearIndependent
  · rw [← hq00]
    exact (D.basis _).2
  · have hmem : q10 ∈ V := (D.basis _).2
    rw [hq10] at hmem
    convert hmem using 1
    apply Subtype.ext
    exact mul_comm _ _
  · rw [← hq01]
    exact (D.basis _).2

theorem ReducedQuadraticBasisData.exists_lowRows01_02
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (he01 : quadraticExponent01 ∈ D.exponentSet)
    (he02 : quadraticExponent02 ∈ D.exponentSet) :
    ∃ a b : ℝ,
      ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2) =
        formMul homogenizingLinearForm (variableLinearForm 1) +
          a • formMul homogenizingLinearForm homogenizingLinearForm ∧
      ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2) =
        formMul (variableLinearForm 1) (variableLinearForm 1) +
          b • formMul homogenizingLinearForm homogenizingLinearForm := by
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q02 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2)
  let a := q01.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let b := q02.1.coeff (boundedExponentFinsupp quadraticExponent00)
  refine ⟨a, b, ?_, ?_⟩
  · apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_zy, coeff_standard_z2]
      simp [a, q01, quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_self _ he01, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01 quadraticExponent01_lt_02, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01 quadraticExponent01_lt_10, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)), coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01 quadraticExponent01_lt_20, coeff_standard_zy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent20]
  · apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_y2, coeff_standard_z2]
      simp [b, q02, quadraticExponent00, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he02 he01 (by native_decide), coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_self _ he02, coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 quadraticExponent02_lt_10, coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)), coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 quadraticExponent02_lt_20, coeff_standard_y2, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent20]

/-- The remaining second-orbit chart contains the block generated by
`y + a z`; two missing constant-shadow reductions determine its tails. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeB02
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeB02)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he02 : quadraticExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q02 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  obtain ⟨a, b, hq01, hq02⟩ := D.exists_lowRows01_02 he01 he02
  change q01 = formMul homogenizingLinearForm (variableLinearForm 1) +
    a • formMul homogenizingLinearForm homogenizingLinearForm at hq01
  change q02 = formMul (variableLinearForm 1) (variableLinearForm 1) +
    b • formMul homogenizingLinearForm homogenizingLinearForm at hq02
  let c := q10.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let d := q11.1.coeff (boundedExponentFinsupp quadraticExponent00)
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
      c • formMul homogenizingLinearForm homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xz, coeff_standard_z2]
      simp [c, quadraticExponent00, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he01 (by native_decide), coeff_standard_xz, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he02 (by native_decide), coeff_standard_xz, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10, coeff_standard_xz, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he11 (by native_decide), coeff_standard_xz, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he10
          (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)), coeff_standard_xz, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      d • formMul homogenizingLinearForm homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff
    intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xy, coeff_standard_z2]
      simp [d, quadraticExponent00, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he01 (by native_decide), coeff_standard_xy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he02 (by native_decide), coeff_standard_xy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he10 (by native_decide), coeff_standard_xy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11, coeff_standard_xy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he11 quadraticExponent11_lt_20, coeff_standard_xy, coeff_standard_z2]
      simp [quadraticExponent00, quadraticExponent11, quadraticExponent20]
  have hcard : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card := by
    rw [hprod, hshape]
    native_decide
  have hab : b = -(a * a) := by
    have hrel : (-(b + a * a)) • cubicMonomialZ3 =
        formMul q01 (variableLinearForm 1) -
          formMul q02 homogenizingLinearForm -
          a • formMul q01 homogenizingLinearForm := by
      rw [hq01, hq02]
      apply Subtype.ext
      simp [cubicMonomialZ3, formMul, homogenizingLinearForm,
        variableLinearForm, MvPolynomial.smul_eq_C_mul]
      ring
    have hmem : (-(b + a * a)) • cubicMonomialZ3 ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hrel]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
        (Submodule.smul_mem _ a
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
    have hout : formLeadingExponent cubicMonomialZ3 cubicMonomialZ3_ne ∉
        boundedExponentLinearShadow D.exponentSet := by
      rw [formLeadingExponent_cubicMonomialZ3, hshape]
      native_decide
    have hz := D.scalar_eq_zero_of_smul_mem_product hcard
      cubicMonomialZ3_ne hout (-(b + a * a)) hmem
    linarith
  have hd : d = -(a * c) := by
    have hrel : (-(d + a * c)) • cubicMonomialZ3 =
        formMul q01 (variableLinearForm 0) -
          formMul q11 homogenizingLinearForm -
          a • formMul q10 homogenizingLinearForm := by
      rw [hq01, hq10, hq11]
      apply Subtype.ext
      simp [cubicMonomialZ3, formMul, homogenizingLinearForm,
        variableLinearForm, MvPolynomial.smul_eq_C_mul]
      ring
    have hmem : (-(d + a * c)) • cubicMonomialZ3 ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hrel]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
        (Submodule.smul_mem _ a
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
    have hout : formLeadingExponent cubicMonomialZ3 cubicMonomialZ3_ne ∉
        boundedExponentLinearShadow D.exponentSet := by
      rw [formLeadingExponent_cubicMonomialZ3, hshape]
      native_decide
    have hz := D.scalar_eq_zero_of_smul_mem_product hcard
      cubicMonomialZ3_ne hout (-(d + a * c)) hmem
    linarith
  let n := variableLinearForm 1 + a • homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hrel : a • homogenizingLinearForm + variableLinearForm 1 = 0 := by
      simpa [n, add_comm] using hn
    have hcoeff := Fintype.linearIndependent_iff.mp
      standardLinearFrame_linearIndependent ![a, 0, 1] (by
        simpa [Fin.sum_univ_three] using hrel)
    have hz := hcoeff (2 : Fin 3)
    simp at hz
  · apply linearFactorQuadrics_le_of_basis_products_mem V
      homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1)
      n standardLinearFrame_linearIndependent
    · have hmem : q01 ∈ V := (D.basis _).2
      rw [hq01] at hmem
      convert hmem using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have h10 : q10 ∈ V := (D.basis _).2
      have h11 : q11 ∈ V := (D.basis _).2
      have hm := V.add_mem h11 (V.smul_mem a h10)
      rw [hq10, hq11, hd] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have h01 : q01 ∈ V := (D.basis _).2
      have h02 : q02 ∈ V := (D.basis _).2
      have hm := V.add_mem h02 (V.smul_mem a h01)
      rw [hq01, hq02, hab] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, formMul, MvPolynomial.smul_eq_C_mul]
      ring

/-- The middle second-orbit chart; its reduced S-polynomials expose the line
`x + e y + (b+ea)z`. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA04
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA04)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he01 : quadraticExponent01 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : quadraticExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q01 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent01 he01)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let q20 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent20 he20)).1 : Form 2)
  let a := q01.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let b := q10.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let c := q10.1.coeff (boundedExponentFinsupp quadraticExponent02)
  let d := q11.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let e := q11.1.coeff (boundedExponentFinsupp quadraticExponent02)
  let f := q20.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let g := q20.1.coeff (boundedExponentFinsupp quadraticExponent02)
  have hq01 : q01 = formMul homogenizingLinearForm (variableLinearForm 1) +
      a • formMul homogenizingLinearForm homogenizingLinearForm := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_zy, coeff_standard_z2]; simp [a, quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_self _ he01, coeff_standard_zy, coeff_standard_z2]; simp [quadraticExponent00, quadraticExponent01]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he01 quadraticExponent01_lt_02, coeff_standard_zy, coeff_standard_z2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he10 (by native_decide), coeff_standard_zy, coeff_standard_z2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he11 (by native_decide), coeff_standard_zy, coeff_standard_z2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he01 he20 (by native_decide), coeff_standard_zy, coeff_standard_z2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent20]
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm +
      b • formMul homogenizingLinearForm homogenizingLinearForm +
      c • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [b, quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he01 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [c, quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10, coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he11 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he20 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent10, quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) +
      d • formMul homogenizingLinearForm homogenizingLinearForm +
      e • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [d, quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he01 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [e, quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he10 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11, coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he20 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent11, quadraticExponent20]
  have hq20 : q20 = formMul (variableLinearForm 0) (variableLinearForm 0) +
      f • formMul homogenizingLinearForm homogenizingLinearForm +
      g • formMul (variableLinearForm 1) (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [f, quadraticExponent00, quadraticExponent02, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he01 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent20]
    · rw [coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [g, quadraticExponent00, quadraticExponent02, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he10 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent10, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he11 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent11, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_self _ he20, coeff_standard_x2, coeff_standard_z2, coeff_standard_y2]; simp [quadraticExponent00, quadraticExponent02, quadraticExponent20]
  have hcard : Module.finrank ℝ (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) =
      (boundedExponentLinearShadow D.exponentSet).card := by rw [hprod, hshape]; native_decide
  let beta := b + e * a
  let F1 : Form 3 := c • cubicMonomialY3 - (d + a * beta) • cubicMonomialZ3
  have hF1mem : F1 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hrel : F1 = formMul q10 (variableLinearForm 1) - formMul q11 homogenizingLinearForm +
        e • formMul q01 (variableLinearForm 1) - beta • formMul q01 homogenizingLinearForm := by
      rw [hq01, hq10, hq11]; apply Subtype.ext
      simp [F1, beta, cubicMonomialY3, cubicMonomialZ3, formMul, homogenizingLinearForm, variableLinearForm, MvPolynomial.smul_eq_C_mul]; ring
    rw [hrel]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
      (Submodule.smul_mem _ e (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
      (Submodule.smul_mem _ beta (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
  have hF1 : F1 = 0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF1mem
    intro t ht; rw [hshape] at ht
    have h00 : t ≠ cubicExponent00 := by
      intro h; subst t
      exact (by native_decide : cubicExponent00 ∉
        boundedExponentLinearShadow quadraticFourEightPivotShapeA04) ht
    have h03 : t ≠ cubicExponent03 := by
      intro h; subst t
      exact (by native_decide : cubicExponent03 ∉
        boundedExponentLinearShadow quadraticFourEightPivotShapeA04) ht
    simp [F1, h00, h03]
  have hc : c = 0 := by
    have h := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent03)) (congrArg Subtype.val hF1)
    have hne : cubicExponent03 ≠ cubicExponent00 := by native_decide
    simp [F1, hne] at h; linarith
  have hd : d = -(a * beta) := by
    have h := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent00)) (congrArg Subtype.val hF1)
    have hne : cubicExponent00 ≠ cubicExponent03 := by native_decide
    simp [F1, hne] at h; linarith
  have hf : f = -(b*b + g*a*a) := by
    have hrel : (-(f + b*b + g*a*a)) • cubicMonomialZ3 =
        formMul q10 (variableLinearForm 0) - formMul q20 homogenizingLinearForm -
        b • formMul q10 homogenizingLinearForm + g • formMul q01 (variableLinearForm 1) -
        (g*a) • formMul q01 homogenizingLinearForm := by
      rw [hq01, hq10, hq20, hc]; apply Subtype.ext
      simp [cubicMonomialZ3, formMul, homogenizingLinearForm, variableLinearForm, MvPolynomial.smul_eq_C_mul]; ring
    have hm : (-(f + b*b + g*a*a)) • cubicMonomialZ3 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
      rw [hrel]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
          (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
        (Submodule.smul_mem _ b (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
        (Submodule.smul_mem _ g (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
        (Submodule.smul_mem _ (g*a) (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
    have hout : formLeadingExponent cubicMonomialZ3 cubicMonomialZ3_ne ∉ boundedExponentLinearShadow D.exponentSet := by rw [formLeadingExponent_cubicMonomialZ3, hshape]; native_decide
    have hz := D.scalar_eq_zero_of_smul_mem_product hcard cubicMonomialZ3_ne hout _ hm
    linarith
  let F3 : Form 3 := (-(g + e*e)) • cubicMonomialY3 +
      (-d*b + a*(f + e*d)) • cubicMonomialZ3
  have hF3mem : F3 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hrel : F3 = formMul q11 (variableLinearForm 0) - formMul q20 (variableLinearForm 1) -
        e • formMul q11 (variableLinearForm 1) - d • formMul q10 homogenizingLinearForm +
        (f+e*d) • formMul q01 homogenizingLinearForm := by
      rw [hq01, hq10, hq11, hq20, hc]; apply Subtype.ext
      simp [F3, cubicMonomialY3, cubicMonomialZ3, formMul, homogenizingLinearForm, variableLinearForm, MvPolynomial.smul_eq_C_mul]; ring
    rw [hrel]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (formMul_mem_submoduleProduct (D.basis _).2 (by simp))
        (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
      (Submodule.smul_mem _ e (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
      (Submodule.smul_mem _ d (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
      (Submodule.smul_mem _ (f+e*d) (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
  have hF3 : F3 = 0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF3mem
    intro t ht; rw [hshape] at ht
    have h00 : t ≠ cubicExponent00 := by
      intro h; subst t
      exact (by native_decide : cubicExponent00 ∉
        boundedExponentLinearShadow quadraticFourEightPivotShapeA04) ht
    have h03 : t ≠ cubicExponent03 := by
      intro h; subst t
      exact (by native_decide : cubicExponent03 ∉
        boundedExponentLinearShadow quadraticFourEightPivotShapeA04) ht
    simp [F3, h00, h03]
  have hg : g = -(e*e) := by
    have h := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent03)) (congrArg Subtype.val hF3)
    have hne : cubicExponent03 ≠ cubicExponent00 := by native_decide
    simp [F3, hne] at h; linarith
  let n := variableLinearForm 0 + e • variableLinearForm 1 + beta • homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hrel : beta • homogenizingLinearForm + variableLinearForm 0 +
        e • variableLinearForm 1 = 0 := by
      simpa [n, add_comm, add_left_comm, add_assoc] using hn
    have hcoeff := Fintype.linearIndependent_iff.mp
      standardLinearFrame_linearIndependent ![beta, 1, e] (by
        simpa [Fin.sum_univ_three] using hrel)
    have hx := hcoeff (1 : Fin 3)
    simp at hx
  · apply linearFactorQuadrics_le_of_basis_products_mem V homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) n standardLinearFrame_linearIndependent
    · have h10 : q10 ∈ V := (D.basis _).2; have h01 : q01 ∈ V := (D.basis _).2
      have hm := V.add_mem h10 (V.smul_mem e h01); rw [hq10, hq01, hc] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, beta, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have h20 : q20 ∈ V := (D.basis _).2; have h11 : q11 ∈ V := (D.basis _).2; have h10 : q10 ∈ V := (D.basis _).2
      have hm := V.add_mem (V.add_mem h20 (V.smul_mem e h11)) (V.smul_mem beta h10)
      rw [hq20, hq11, hq10, hc, hd, hf, hg] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, beta, formMul, MvPolynomial.smul_eq_C_mul]
      ring
    · have h11 : q11 ∈ V := (D.basis _).2; have h01 : q01 ∈ V := (D.basis _).2
      have hm := V.add_mem h11 (V.smul_mem beta h01); rw [hq11, hq01, hd] at hm
      convert hm using 1
      apply Subtype.ext
      simp [n, beta, formMul, MvPolynomial.smul_eq_C_mul]
      ring

/-- The high-pivot first-orbit chart; two S-polynomials expose the line
`x + d y + c z`. -/
theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA05
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA05)
    (hprod : Module.finrank ℝ (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  have he02 : quadraticExponent02 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he10 : quadraticExponent10 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he11 : quadraticExponent11 ∈ D.exponentSet := by rw [hshape]; native_decide
  have he20 : quadraticExponent20 ∈ D.exponentSet := by rw [hshape]; native_decide
  let q02 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent02 he02)).1 : Form 2)
  let q10 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent10 he10)).1 : Form 2)
  let q11 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent11 he11)).1 : Form 2)
  let q20 : Form 2 := ((D.basis (D.basisIndexOfExponent quadraticExponent20 he20)).1 : Form 2)
  let a := q02.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let b := q02.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let c := q10.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let d := q10.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let e := q11.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let f := q11.1.coeff (boundedExponentFinsupp quadraticExponent01)
  let g := q20.1.coeff (boundedExponentFinsupp quadraticExponent00)
  let h := q20.1.coeff (boundedExponentFinsupp quadraticExponent01)
  have hq02 : q02 = formMul (variableLinearForm 1) (variableLinearForm 1) + a • formMul homogenizingLinearForm homogenizingLinearForm + b • formMul homogenizingLinearForm (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [a, quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [b, quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_self _ he02, coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 quadraticExponent02_lt_10, coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 (boundedExponentFinsupp_lex_lt_of_first _ _ (by decide)), coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_lt _ _ he02 quadraticExponent02_lt_20, coeff_standard_y2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent20]
  have hq10 : q10 = formMul (variableLinearForm 0) homogenizingLinearForm + c • formMul homogenizingLinearForm homogenizingLinearForm + d • formMul homogenizingLinearForm (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [c, quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [d, quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he02 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_self _ he10, coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he11 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he10 he20 (by native_decide), coeff_standard_xz, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10, quadraticExponent20]
  have hq11 : q11 = formMul (variableLinearForm 0) (variableLinearForm 1) + e • formMul homogenizingLinearForm homogenizingLinearForm + f • formMul homogenizingLinearForm (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [e, quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [f, quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he02 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he10 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_self _ he11, coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent11]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he11 he20 (by native_decide), coeff_standard_xy, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent11, quadraticExponent20]
  have hq20 : q20 = formMul (variableLinearForm 0) (variableLinearForm 0) + g • formMul homogenizingLinearForm homogenizingLinearForm + h • formMul homogenizingLinearForm (variableLinearForm 1) := by
    apply form_ext_of_bounded_coeff; intro s
    rcases quadraticExponent_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Submodule.coe_add, Submodule.coe_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · rw [coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [g, quadraticExponent00, quadraticExponent01, quadraticExponent20]
    · rw [coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [h, quadraticExponent00, quadraticExponent01, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he02 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent02, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he10 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent10, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_of_ne _ _ he20 he11 (by native_decide), coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent11, quadraticExponent20]
    · rw [D.coeff_basisIndexOfExponent_self _ he20, coeff_standard_x2, coeff_standard_z2, coeff_standard_zy]; simp [quadraticExponent00, quadraticExponent01, quadraticExponent20]
  have hcard : Module.finrank ℝ (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = (boundedExponentLinearShadow D.exponentSet).card := by rw [hprod, hshape]; native_decide
  let F1 : Form 3 := (c-f-d*b) • cubicMonomialZ2Y + (-e-d*a) • cubicMonomialZ3
  have hF1mem : F1 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hr : F1 = formMul q10 (variableLinearForm 1) - formMul q11 homogenizingLinearForm - d • formMul q02 homogenizingLinearForm := by
      rw [hq02,hq10,hq11]; apply Subtype.ext
      simp [F1,cubicMonomialZ2Y,cubicMonomialZ3,formMul,homogenizingLinearForm,variableLinearForm,MvPolynomial.smul_eq_C_mul]; ring
    rw [hr]; exact Submodule.sub_mem _ (Submodule.sub_mem _
      (formMul_mem_submoduleProduct (D.basis _).2 (by simp)) (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
      (Submodule.smul_mem _ d (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
  have hF1 : F1=0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF1mem; intro t ht; rw [hshape] at ht
    have h00 : t≠cubicExponent00 := by intro h'; subst t; exact (by native_decide : cubicExponent00 ∉ boundedExponentLinearShadow quadraticFourEightPivotShapeA05) ht
    have h01 : t≠cubicExponent01 := by intro h'; subst t; exact (by native_decide : cubicExponent01 ∉ boundedExponentLinearShadow quadraticFourEightPivotShapeA05) ht
    simp [F1,h00,h01]
  have hf : f = c-d*b := by
    have z := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent01)) (congrArg Subtype.val hF1)
    have hn : cubicExponent01≠cubicExponent00 := by native_decide
    simp [F1,hn] at z; linarith
  have he : e = -(d*a) := by
    have z := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent00)) (congrArg Subtype.val hF1)
    have hn : cubicExponent00≠cubicExponent01 := by native_decide
    simp [F1,hn] at z; linarith
  let F2 : Form 3 := (-(h+c*d+d*f)) • cubicMonomialZ2Y + (-(g+c*c+d*e)) • cubicMonomialZ3
  have hF2mem : F2 ∈ submoduleProduct V (⊤ : Submodule ℝ (Form 1)) := by
    have hr : F2 = formMul q10 (variableLinearForm 0) - formMul q20 homogenizingLinearForm - c • formMul q10 homogenizingLinearForm - d • formMul q11 homogenizingLinearForm := by
      rw [hq10,hq11,hq20]; apply Subtype.ext
      simp [F2,cubicMonomialZ2Y,cubicMonomialZ3,formMul,homogenizingLinearForm,variableLinearForm,MvPolynomial.smul_eq_C_mul]; ring
    rw [hr]; exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (formMul_mem_submoduleProduct (D.basis _).2 (by simp)) (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
      (Submodule.smul_mem _ c (formMul_mem_submoduleProduct (D.basis _).2 (by simp))))
      (Submodule.smul_mem _ d (formMul_mem_submoduleProduct (D.basis _).2 (by simp)))
  have hF2 : F2=0 := by
    apply D.eq_zero_of_shadow_bounded_coeff_zero hcard hF2mem; intro t ht; rw [hshape] at ht
    have h00 : t≠cubicExponent00 := by intro h'; subst t; exact (by native_decide : cubicExponent00 ∉ boundedExponentLinearShadow quadraticFourEightPivotShapeA05) ht
    have h01 : t≠cubicExponent01 := by intro h'; subst t; exact (by native_decide : cubicExponent01 ∉ boundedExponentLinearShadow quadraticFourEightPivotShapeA05) ht
    simp [F2,h00,h01]
  have hh : h = -(c*d+d*f) := by
    have z := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent01)) (congrArg Subtype.val hF2)
    have hn : cubicExponent01≠cubicExponent00 := by native_decide
    simp [F2,hn] at z; linarith
  have hg : g = -(c*c+d*e) := by
    have z := congrArg (MvPolynomial.coeff (boundedExponentFinsupp cubicExponent00)) (congrArg Subtype.val hF2)
    have hn : cubicExponent00≠cubicExponent01 := by native_decide
    simp [F2,hn] at z; linarith
  let n := variableLinearForm 0+d•variableLinearForm 1+c•homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hr : c•homogenizingLinearForm+variableLinearForm 0+d•variableLinearForm 1=0 := by simpa [n,add_comm,add_left_comm,add_assoc] using hn
    have hcfs := Fintype.linearIndependent_iff.mp standardLinearFrame_linearIndependent ![c,1,d] (by simpa [Fin.sum_univ_three] using hr)
    have hx := hcfs (1:Fin 3); simp at hx
  · apply linearFactorQuadrics_le_of_basis_products_mem V homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) n standardLinearFrame_linearIndependent
    · have hm : q10∈V := (D.basis _).2; rw [hq10] at hm
      convert hm using 1; apply Subtype.ext; simp [n,formMul,MvPolynomial.smul_eq_C_mul]; ring
    · have h20 : q20∈V := (D.basis _).2; have h11:q11∈V := (D.basis _).2; have h10:q10∈V := (D.basis _).2
      have hm:=V.add_mem (V.add_mem h20 (V.smul_mem d h11)) (V.smul_mem c h10); rw [hq20,hq11,hq10,hf,he,hh,hg,hf,he] at hm
      convert hm using 1; apply Subtype.ext; simp [n,formMul,MvPolynomial.smul_eq_C_mul]; ring
    · have h11:q11∈V := (D.basis _).2; have h02:q02∈V := (D.basis _).2
      have hm:=V.add_mem h11 (V.smul_mem d h02); rw [hq11,hq02,hf,he] at hm
      convert hm using 1; apply Subtype.ext; simp [n,formMul,MvPolynomial.smul_eq_C_mul]; ring

/-- The first reduced equality orbit contains the full line block
`(y + a e) S₁`. -/
theorem linearFactorQuadrics_le_span_quadraticFourEightNormalFormA
    (e x y : Form 1) (a : ℝ)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1)) :
    linearFactorQuadrics (y + a • e) ≤
      Submodule.span ℝ
        (Set.range (quadraticFourEightNormalFormA e x y a)) := by
  apply formMul_mem_span_quadraticNormalForm_of_basis e x y (y + a • e)
    hbase (quadraticFourEightNormalFormA e x y a)
  · have h0 : quadraticFourEightNormalFormA e x y a 0 ∈
        Submodule.span ℝ
          (Set.range (quadraticFourEightNormalFormA e x y a)) :=
      Submodule.subset_span
      (show quadraticFourEightNormalFormA e x y a 0 ∈
        Set.range (quadraticFourEightNormalFormA e x y a) from ⟨0, rfl⟩)
    have h1 : quadraticFourEightNormalFormA e x y a 1 ∈
        Submodule.span ℝ
          (Set.range (quadraticFourEightNormalFormA e x y a)) :=
      Submodule.subset_span
      (show quadraticFourEightNormalFormA e x y a 1 ∈
        Set.range (quadraticFourEightNormalFormA e x y a) from ⟨1, rfl⟩)
    convert Submodule.add_mem _ h1 (Submodule.smul_mem _ a h0) using 1
    apply Subtype.ext
    simp [quadraticFourEightNormalFormA, formMul,
      MvPolynomial.smul_eq_C_mul]
    ring
  · have h3 : quadraticFourEightNormalFormA e x y a 3 ∈
        Submodule.span ℝ
          (Set.range (quadraticFourEightNormalFormA e x y a)) :=
      Submodule.subset_span
      (show quadraticFourEightNormalFormA e x y a 3 ∈
        Set.range (quadraticFourEightNormalFormA e x y a) from ⟨3, rfl⟩)
    convert h3 using 1
    apply Subtype.ext
    simp [quadraticFourEightNormalFormA, formMul,
      MvPolynomial.smul_eq_C_mul]
    ring
  · have h1 : quadraticFourEightNormalFormA e x y a 1 ∈
        Submodule.span ℝ
          (Set.range (quadraticFourEightNormalFormA e x y a)) :=
      Submodule.subset_span
      (show quadraticFourEightNormalFormA e x y a 1 ∈
        Set.range (quadraticFourEightNormalFormA e x y a) from ⟨1, rfl⟩)
    have h2 : quadraticFourEightNormalFormA e x y a 2 ∈
        Submodule.span ℝ
          (Set.range (quadraticFourEightNormalFormA e x y a)) :=
      Submodule.subset_span
      (show quadraticFourEightNormalFormA e x y a 2 ∈
        Set.range (quadraticFourEightNormalFormA e x y a) from ⟨2, rfl⟩)
    convert Submodule.add_mem _ h2 (Submodule.smul_mem _ a h1) using 1
    apply Subtype.ext
    simp [quadraticFourEightNormalFormA, formMul,
      MvPolynomial.smul_eq_C_mul]
    ring

theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeA00
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeA00) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  obtain ⟨a, hV⟩ := D.span_eq_normalFormA_of_shapeA00 hshape
  let n := variableLinearForm 1 + a • homogenizingLinearForm
  refine ⟨n, ?_, ?_⟩
  · intro hn
    have hrel : a • homogenizingLinearForm + variableLinearForm 1 = 0 := by
      simpa [n, add_comm] using hn
    have hcoeff := Fintype.linearIndependent_iff.mp
      standardLinearFrame_linearIndependent ![a, 0, 1] (by
        simpa [Fin.sum_univ_three] using hrel)
    have h := hcoeff (2 : Fin 3)
    simp at h
  · rw [hV]
    exact linearFactorQuadrics_le_span_quadraticFourEightNormalFormA
      homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) a
      standardLinearFrame_linearIndependent

/-- The second reduced equality orbit contains `e S₁`. -/
theorem linearFactorQuadrics_le_span_quadraticFourEightNormalFormB
    (e x y : Form 1) (a : ℝ)
    (hbase : LinearIndependent ℝ (![e, x, y] : Fin 3 → Form 1)) :
    linearFactorQuadrics e ≤ Submodule.span ℝ
      (Set.range (quadraticFourEightNormalFormB e x y a)) := by
  apply formMul_mem_span_quadraticNormalForm_of_basis e x y e hbase
    (quadraticFourEightNormalFormB e x y a)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩

theorem ReducedQuadraticBasisData.hasLinearFactorBlock_of_shapeB00
    {V : Submodule ℝ (Form 2)} (D : ReducedQuadraticBasisData V)
    (hshape : D.exponentSet = quadraticFourEightPivotShapeB00)
    (hprod : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  obtain ⟨a, hV⟩ := D.span_eq_normalFormB_of_shapeB00 hshape hprod
  refine ⟨homogenizingLinearForm, homogenizingLinearForm_ne_zero, ?_⟩
  rw [hV]
  exact linearFactorQuadrics_le_span_quadraticFourEightNormalFormB
    homogenizingLinearForm (variableLinearForm 0) (variableLinearForm 1) a
    standardLinearFrame_linearIndependent

/-! ## Dispatching the reduced equality shapes

The eight completed charts leave only the `A02` reduced-pivot chart.  We
isolate that chart as a deliberately narrow predicate, so its coefficient
calculation can be completed independently without hiding any further
classification assumption. -/

/-- The sole remaining reduced quadratic chart: an `A02` echelon basis with
eight-dimensional linear shadow contains a full linear-factor block. -/
def HasQuadraticFourEightShapeA02LinearFactorBlock : Prop :=
  ∀ (V : Submodule ℝ (Form 2)) (D : ReducedQuadraticBasisData V),
    D.exponentSet = quadraticFourEightPivotShapeA02 →
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8 →
    ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V

/-- The eight proved charts together with the explicit `A02` chart statement
give the unconditional four-quadric line-block classification. -/
theorem hasQuadraticFourEightLinearFactorBlock_of_shapeA02
    (hA02 : HasQuadraticFourEightShapeA02LinearFactorBlock) :
    HasQuadraticFourEightLinearFactorBlock := by
  intro V hV hshadow
  obtain ⟨D⟩ := exists_reducedQuadraticBasisData V
  rcases D.hasFourEightPivotShape hV hshadow with
    hA00 | hA01 | hshapeA02 | hA03 | hA04 | hA05 | hB00 | hB01 | hB02
  · exact D.hasLinearFactorBlock_of_shapeA00 hA00
  · exact D.hasLinearFactorBlock_of_shapeA01 hA01
  · exact hA02 V D hshapeA02 hshadow
  · exact D.hasLinearFactorBlock_of_shapeA03 hA03 hshadow
  · exact D.hasLinearFactorBlock_of_shapeA04 hA04 hshadow
  · exact D.hasLinearFactorBlock_of_shapeA05 hA05 hshadow
  · exact D.hasLinearFactorBlock_of_shapeB00 hB00 hshadow
  · exact D.hasLinearFactorBlock_of_shapeB01 hB01 hshadow
  · exact D.hasLinearFactorBlock_of_shapeB02 hB02 hshadow

/-- Sharp quadratic persistence, with the only remaining proof obligation
made explicit as the `A02` reduced chart. -/
theorem finrank_quadraticSecondProduct_le_thirteen_of_four_eight_of_shapeA02
    (hA02 : HasQuadraticFourEightShapeA02LinearFactorBlock)
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4)
    (hshadow : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 13 := by
  exact finrank_quadraticSecondProduct_le_thirteen_of_four_eight
    (hasQuadraticFourEightLinearFactorBlock_of_shapeA02 hA02) V hV hshadow

/-! ## The honest maximal-overlap reduction in shadow eleven -/

/-- The weak generic persistence needed away from maximal overlap.  Unlike
the false bound `17` for arbitrary five-planes, the bound `18` is exactly
the value needed when the fixed-block overlap is at most three. -/
def HasGcdFreeFiveCubicShadowElevenWeakPersistence : Prop :=
  ∀ L : Submodule ℝ (Form 3),
    Module.finrank ℝ L = 5 →
    ¬ CubicSubspaceHasCommonLinearFactor L →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11 →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 18

/-- The quadratic section visible in the maximal fixed-block overlap:
`e*a` is a factor cubic and `q*a` already lies in its linear shadow. -/
def flat22MaximalOverlapQuadraticSection
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    Submodule ℝ (Form 2) :=
  L.comap (formMulLeft (b := 2) e) ⊓
    (submoduleProduct L (⊤ : Submodule ℝ (Form 1))).comap
      (formMulLeft (b := 2) q)

/-- Multiplication by the two fixed CI generators on the quadratic
section. -/
def flat22MaximalOverlapQuadraticSectionMap
    (e : Form 1) (q : Form 2) : Form 2 →ₗ[ℝ] Form 5 :=
  (formMulLeft (b := 4) e).comp (formMulLeft (b := 2) q)

@[simp] theorem flat22MaximalOverlapQuadraticSectionMap_apply
    (e : Form 1) (q : Form 2) (a : Form 2) :
    flat22MaximalOverlapQuadraticSectionMap e q a =
      formMul e (formMul q a) := rfl

/-- Coprime cancellation identifies the quadratic maximal-overlap section
exactly with the actual intersection `e(LS₁) ∩ qL`. -/
theorem range_flat22MaximalOverlapQuadraticSectionMap_eq_fixedBlocks_inf
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    LinearMap.range
        ((flat22MaximalOverlapQuadraticSectionMap e q).domRestrict
          (flat22MaximalOverlapQuadraticSection L e q)) =
      fixedLinearShadowBlock L e ⊓ fixedQuadraticFactorBlock L q := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have hea : formMul e (a : Form 2) ∈ L := a.2.1
    have hqa : formMul q (a : Form 2) ∈
        submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := a.2.2
    constructor
    · exact ⟨⟨formMul q (a : Form 2), hqa⟩, rfl⟩
    · refine ⟨⟨formMul e (a : Form 2), hea⟩, ?_⟩
      apply Subtype.ext
      change (formMul (formMul e (a : Form 2)) q).1 =
        (formMul e (formMul q (a : Form 2))).1
      simp only [formMul]
      ring
  · intro z hz
    obtain ⟨p, hp⟩ := hz.1
    obtain ⟨f, hf⟩ := hz.2
    have hpeq : formMul e (p : Form 4) = formMul (f : Form 3) q := by
      exact hp.trans hf.symm
    have hhom := congrArg homogenizeForm hpeq
    rw [homogenizeForm_formMul, homogenizeForm_formMul] at hhom
    have heDvd : homogenizeForm e ∣
        homogenizeForm q * homogenizeForm (f : Form 3) := by
      refine ⟨homogenizeForm (p : Form 4), ?_⟩
      simpa [mul_comm] using hhom.symm
    have heDvdF : homogenizeForm e ∣ homogenizeForm (f : Form 3) :=
      heq.dvd_of_dvd_mul_left heDvd
    obtain ⟨a, ha⟩ :=
      exists_quadraticFactor_of_homogenize_dvd e he (f : Form 3) heDvdF
    have hpa : (p : Form 4) = formMul q a := by
      apply formMulLeft_injective he
      change formMul e (p : Form 4) = formMul e (formMul q a)
      calc
        formMul e (p : Form 4) = formMul (f : Form 3) q := hpeq
        _ = formMul e (formMul q a) := by
          rw [ha]
          apply Subtype.ext
          simp only [formMul]
          ring
    let av : flat22MaximalOverlapQuadraticSection L e q :=
      ⟨a, ⟨by change formMul e a ∈ L; rw [← ha]; exact f.2,
        by change formMul q a ∈
          (submoduleProduct L (⊤ : Submodule ℝ (Form 1)) :
            Submodule ℝ (Form 4)); rw [← hpa]; exact p.2⟩⟩
    refine ⟨av, ?_⟩
    change formMul e (formMul q a) = z
    rw [← hpa]
    exact hp

/-- Multiplication by nonzero `e*q` is injective on the quadratic section. -/
theorem flat22MaximalOverlapQuadraticSectionMap_injective
    (e : Form 1) (q : Form 2) (he : e ≠ 0) (hq : q ≠ 0) :
    Function.Injective (flat22MaximalOverlapQuadraticSectionMap e q) := by
  intro a b hab
  apply formMulLeft_injective hq
  apply formMulLeft_injective he
  change formMul e (formMul q a) = formMul e (formMul q b)
  exact hab

/-- Hence an overlap of dimension four produces an honest four-dimensional
quadratic section. -/
theorem finrank_flat22MaximalOverlapQuadraticSection_eq_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    Module.finrank ℝ (flat22MaximalOverlapQuadraticSection L e q) = 4 := by
  rw [← range_flat22MaximalOverlapQuadraticSectionMap_eq_fixedBlocks_inf
    L e q he heq] at hoverlap
  rw [LinearMap.finrank_range_of_inj] at hoverlap
  · exact hoverlap
  · exact (flat22MaximalOverlapQuadraticSectionMap_injective e q he hq).comp
      Subtype.val_injective

/-- Coprimality and gcd-freeness force at least one dimension of `qL` to
survive modulo the full degree-five block divisible by `e`.  This is the
missing strictness in the general inequality `r + t ≤ 5`. -/
theorem one_le_fixedQuadraticBlockImageModLinearDimension_of_coprime_of_noCommon
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L) :
    1 ≤ fixedQuadraticBlockImageModLinearDimension L e q := by
  let Q := fixedQuadraticFactorBlock L q
  let Z := fixedLinearDegreeFiveBlock e
  have hnot : ¬ Q ≤ Z := by
    intro hle
    apply hnoCommon
    refine ⟨e, he, ?_⟩
    intro f hf
    have hqf : formMul (f : Form 3) q ∈ Q := by
      exact ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨p, hp⟩ := hle hqf
    change formMul e (p : Form 4) = formMul (f : Form 3) q at hp
    have hhom := congrArg (@homogenizeForm 5) hp
    have heDvdProduct : homogenizeForm e ∣
        homogenizeForm (f : Form 3) * homogenizeForm q := by
      refine ⟨homogenizeForm (p : Form 4), ?_⟩
      simpa using hhom.symm
    have heDvdF : homogenizeForm e ∣ homogenizeForm (f : Form 3) :=
      heq.dvd_of_dvd_mul_right heDvdProduct
    exact exists_quadraticFactor_of_homogenize_dvd e he (f : Form 3) heDvdF
  change 1 ≤ Module.finrank ℝ ↑(Q ⊔ Z) - Module.finrank ℝ Z
  have hZle : Module.finrank ℝ Z ≤ Module.finrank ℝ ↑(Q ⊔ Z) :=
    Submodule.finrank_mono le_sup_right
  have hZne : Module.finrank ℝ Z ≠ Module.finrank ℝ ↑(Q ⊔ Z) := by
    intro hdim
    have heqSup : Z = Q ⊔ Z :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right hdim
    apply hnot
    intro f hf
    have hfsup : f ∈ Q ⊔ Z := (show Q ≤ Q ⊔ Z from le_sup_left) hf
    rw [← heqSup] at hfsup
    exact hfsup
  omega

/-- At overlap four the quotient dimension is exactly one, so equality holds
in `r + t ≤ 5`. -/
theorem fixedQuadraticBlockImageModLinearDimension_eq_one_of_overlap_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    fixedQuadraticBlockImageModLinearDimension L e q = 1 := by
  have hle := fixedBlocks_overlap_add_imageModLinear_le_five L e q hq hL
  have hpos :=
    one_le_fixedQuadraticBlockImageModLinearDimension_of_coprime_of_noCommon
      L e q he heq hnoCommon
  omega

/-- The ordinary quadratic colon by the fixed linear generator. -/
def flat22LinearColonQuadraticSection
    (L : Submodule ℝ (Form 3)) (e : Form 1) : Submodule ℝ (Form 2) :=
  L.comap (formMulLeft (b := 2) e)

/-- In the maximal-overlap case the extra `q*a ∈ L S₁` condition is
automatic, so the stable section is the full linear colon. -/
theorem flat22MaximalOverlapQuadraticSection_eq_linearColon_of_overlap_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    flat22MaximalOverlapQuadraticSection L e q =
      flat22LinearColonQuadraticSection L e := by
  apply le_antisymm inf_le_left
  intro a ha
  refine ⟨ha, ?_⟩
  have ht := fixedQuadraticBlockImageModLinearDimension_eq_one_of_overlap_four
    L e q he hq hL heq hnoCommon hoverlap
  apply fixedQuadratic_mul_mem_linearShadow_of_maximalOverlap
    L e q he hq hL
  · omega
  · exact ha

/-- Consequently the full linear colon has dimension four. -/
theorem finrank_flat22LinearColonQuadraticSection_eq_four_of_overlap_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    Module.finrank ℝ (flat22LinearColonQuadraticSection L e) = 4 := by
  rw [← flat22MaximalOverlapQuadraticSection_eq_linearColon_of_overlap_four
    L e q he hq hL heq hnoCommon hoverlap]
  exact finrank_flat22MaximalOverlapQuadraticSection_eq_four
    L e q he hq heq hoverlap

/-- The linear cofactors which occur in the full flat presentation of `L`. -/
def flat22PresentationLinearCofactorSpace
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    Submodule ℝ (Form 1) :=
  (flat22PresentationPreimage L e q).map
    (LinearMap.snd ℝ (Form 2) (Form 1))

/-- Embed the linear colon into the presentation space by `a ↦ (a,0)`. -/
def flat22LinearColonToPresentation
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    flat22LinearColonQuadraticSection L e →ₗ[ℝ]
      flat22PresentationPreimage L e q where
  toFun a := ⟨((a : Form 2), 0), by
    change formMul e (a : Form 2) + formMul q (0 : Form 1) ∈ L
    rw [formMul_zero_right, add_zero]
    exact a.2⟩
  map_add' a b := by
    apply Subtype.ext
    ext <;> simp
  map_smul' c a := by
    apply Subtype.ext
    ext <;> simp

theorem flat22LinearColonToPresentation_injective
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    Function.Injective (flat22LinearColonToPresentation L e q) := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x ↦ x.1.1) hab

/-- Four colon directions inside the kernel of second projection bound the
linear-cofactor projection of the six-dimensional presentation by two. -/
theorem finrank_flat22PresentationLinearCofactorSpace_le_two_of_colon_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hL : Module.finrank ℝ L = 5)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q))
    (hcolon : Module.finrank ℝ
      (flat22LinearColonQuadraticSection L e) = 4) :
    Module.finrank ℝ (flat22PresentationLinearCofactorSpace L e q) ≤ 2 := by
  let P := flat22PresentationPreimage L e q
  let π : P →ₗ[ℝ] Form 1 :=
    (LinearMap.snd ℝ (Form 2) (Form 1)).domRestrict P
  have hP : Module.finrank ℝ P = 6 :=
    finrank_flat22PresentationPreimage_eq_six_of_coprime
      L e q he heq hL hrange
  have hcolonKer : 4 ≤ Module.finrank ℝ (LinearMap.ker π) := by
    calc
      4 = Module.finrank ℝ
          (flat22LinearColonQuadraticSection L e) := hcolon.symm
      _ = Module.finrank ℝ
          (LinearMap.range (flat22LinearColonToPresentation L e q)) := by
        symm
        exact LinearMap.finrank_range_of_inj
          (flat22LinearColonToPresentation_injective L e q)
      _ ≤ Module.finrank ℝ (LinearMap.ker π) := by
        apply Submodule.finrank_mono
        rintro _ ⟨a, rfl⟩
        rw [LinearMap.mem_ker]
        rfl
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := P) π
  have hrangeEq : LinearMap.range π =
      flat22PresentationLinearCofactorSpace L e q := by
    change LinearMap.range
        ((LinearMap.snd ℝ (Form 2) (Form 1)).domRestrict P) =
      P.map (LinearMap.snd ℝ (Form 2) (Form 1))
    exact LinearMap.range_domRestrict P
      (LinearMap.snd ℝ (Form 2) (Form 1))
  rw [hP, hrangeEq] at hrankNullity
  omega

theorem fixedLinearGenerator_mem_flat22PresentationLinearCofactorSpace
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    e ∈ flat22PresentationLinearCofactorSpace L e q := by
  refine ⟨flat22PresentationRelation e q,
    flat22PresentationRelation_mem_preimage L e q, rfl⟩

/-- If all presentation linear cofactors were proportional to `e`, every
cubic in `L` would be divisible by `e`.  Gcd-freeness therefore upgrades the
rank bound above to the exact value two. -/
theorem finrank_flat22PresentationLinearCofactorSpace_eq_two_of_colon_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hL : Module.finrank ℝ L = 5)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hcolon : Module.finrank ℝ
      (flat22LinearColonQuadraticSection L e) = 4) :
    Module.finrank ℝ
      (flat22PresentationLinearCofactorSpace L e q) = 2 := by
  let N := flat22PresentationLinearCofactorSpace L e q
  have hle : Module.finrank ℝ N ≤ 2 :=
    finrank_flat22PresentationLinearCofactorSpace_le_two_of_colon_four
      L e q he heq hL hrange hcolon
  have hone : 1 ≤ Module.finrank ℝ N := by
    exact Submodule.one_le_finrank_iff.mpr ((N.ne_bot_iff).mpr
      ⟨e, fixedLinearGenerator_mem_flat22PresentationLinearCofactorSpace
        L e q, he⟩)
  by_contra htwo
  change Module.finrank ℝ N ≠ 2 at htwo
  have hNdim : Module.finrank ℝ N = 1 := by omega
  have hspanLe : ℝ ∙ e ≤ N := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact fixedLinearGenerator_mem_flat22PresentationLinearCofactorSpace
      L e q
  have hspanDim : Module.finrank ℝ (ℝ ∙ e) = 1 :=
    finrank_span_singleton he
  have hspanEq : ℝ ∙ e = N :=
    Submodule.eq_of_le_of_finrank_eq hspanLe (by rw [hspanDim, hNdim])
  apply hnoCommon
  refine ⟨e, he, ?_⟩
  intro f hf
  obtain ⟨x, hx⟩ := hrange hf
  have hxP : x ∈ flat22PresentationPreimage L e q := by
    change flat22PresentationDegreeThreeMap e q x ∈ L
    rw [hx]
    exact hf
  have hxsndN : x.2 ∈ N := ⟨x, hxP, rfl⟩
  have hxsndSpan : x.2 ∈ ℝ ∙ e := by
    rw [hspanEq]
    exact hxsndN
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxsndSpan
  refine ⟨x.1 + c • q, ?_⟩
  rw [← hx]
  apply Subtype.ext
  have hcVal := congrArg Subtype.val hc
  change (flat22PresentationDegreeThreeMap e q x).1 =
    (formMul e (x.1 + c • q)).1
  simp only [flat22PresentationDegreeThreeMap, LinearMap.coe_mk,
    AddHom.coe_mk, formMul, Submodule.coe_add, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul]
  rw [← hcVal]
  simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
  ring

/-- The second component of the first presentation shadow is generated by
the linear-cofactor space times all linear forms. -/
theorem flat22PresentationLinearShadow_second_mem_cofactorProduct
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    {x : Form 3 × Form 2}
    (hx : x ∈ flat22PresentationLinearShadow
      (flat22PresentationPreimage L e q)) :
    x.2 ∈ submoduleProduct
      (flat22PresentationLinearCofactorSpace L e q)
      (⊤ : Submodule ℝ (Form 1)) := by
  refine Submodule.span_induction
    (p := fun y _hy ↦ y.2 ∈ submoduleProduct
      (flat22PresentationLinearCofactorSpace L e q)
      (⊤ : Submodule ℝ (Form 1))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z, rfl⟩
    exact formMul_mem_submoduleProduct
      (⟨(z.1 : Form 2 × Form 1), z.1.2, rfl⟩ :
        (z.1 : Form 2 × Form 1).2 ∈
          flat22PresentationLinearCofactorSpace L e q) z.2.2
  · exact Submodule.zero_mem _
  · intro a b _ha _hb ha hb
    exact Submodule.add_mem _ ha hb
  · intro c a _ha ha
    exact Submodule.smul_mem _ c ha

/-- Maximal overlap makes every colon quadric a quadratic in the two
presentation linear cofactors.  The proof cancels `q` modulo `e` in the
degree-four presentation. -/
theorem flat22LinearColon_le_cofactorProduct_of_overlap_four
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    flat22LinearColonQuadraticSection L e ≤
      submoduleProduct (flat22PresentationLinearCofactorSpace L e q)
        (⊤ : Submodule ℝ (Form 1)) := by
  intro a ha
  have ht := fixedQuadraticBlockImageModLinearDimension_eq_one_of_overlap_four
    L e q he hq hL heq hnoCommon hoverlap
  have hqa : formMul q (a : Form 2) ∈
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    apply fixedQuadratic_mul_mem_linearShadow_of_maximalOverlap
      L e q he hq hL
    · omega
    · exact ha
  let P := flat22PresentationPreimage L e q
  have hmap :
      (flat22PresentationLinearShadow P).map
          (flat22PresentationDegreeFourMap e q) =
        submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    rw [map_flat22PresentationLinearShadow,
      map_flat22PresentationPreimage_eq L e q hrange]
  rw [← hmap] at hqa
  obtain ⟨x, hx, hxmap⟩ := hqa
  have hxb : x.2 ∈ submoduleProduct
      (flat22PresentationLinearCofactorSpace L e q)
      (⊤ : Submodule ℝ (Form 1)) :=
    flat22PresentationLinearShadow_second_mem_cofactorProduct
      L e q hx
  have heDvd : homogenizeForm e ∣
      homogenizeForm ((a : Form 2) - x.2) := by
    have hEq : formMul e x.1 + formMul q x.2 =
        formMul q (a : Form 2) := by
      exact hxmap
    have hhom := congrArg (@homogenizeForm 4) hEq
    rw [homogenizeForm_add, homogenizeForm_formMul,
      homogenizeForm_formMul, homogenizeForm_formMul] at hhom
    have hdivProduct : homogenizeForm e ∣
        homogenizeForm q * homogenizeForm ((a : Form 2) - x.2) := by
      refine ⟨homogenizeForm x.1, ?_⟩
      rw [homogenizeForm_sub]
      linear_combination hhom.symm
    exact heq.dvd_of_dvd_mul_left hdivProduct
  obtain ⟨ell, hell⟩ := exists_linearFactor_of_homogenize_dvd
    e he ((a : Form 2) - x.2) heDvd
  have heell : formMul e ell ∈ submoduleProduct
      (flat22PresentationLinearCofactorSpace L e q)
      (⊤ : Submodule ℝ (Form 1)) :=
    formMul_mem_submoduleProduct
      (fixedLinearGenerator_mem_flat22PresentationLinearCofactorSpace
        L e q) Submodule.mem_top
  have haeq : (a : Form 2) = x.2 + formMul e ell := by
    rw [← hell]
    abel
  rw [haeq]
  exact Submodule.add_mem _ hxb heell

/-- A two-dimensional linear subspace admits an independent displayed pair
whose span is the original subspace. -/
theorem exists_independent_linearPair_span_eq_of_finrank_two
    (N : Submodule ℝ (Form 1)) (hN : Module.finrank ℝ N = 2) :
    ∃ a : Fin 2 → Form 1,
      LinearIndependent ℝ a ∧ Submodule.span ℝ (Set.range a) = N := by
  obtain ⟨a, haLI, hrep⟩ :=
    exists_linearIndependent_pair_of_finrank_eq_two N hN
  let H := Submodule.span ℝ (Set.range a)
  have hNle : N ≤ H := by
    intro x hx
    obtain ⟨c, d, hcd⟩ := hrep x hx
    rw [hcd]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ d (Submodule.subset_span ⟨1, rfl⟩)
  have hH : Module.finrank ℝ H = 2 := by
    rw [show H = Submodule.span ℝ (Set.range a) by rfl,
      finrank_span_eq_card haLI, Fintype.card_fin]
  have hEq : N = H :=
    Submodule.eq_of_le_of_finrank_eq hNle (by rw [hN, hH])
  exact ⟨a, haLI, hEq.symm⟩

theorem finrank_linearCofactorQuadraticProduct_eq_five
    (N : Submodule ℝ (Form 1)) (hN : Module.finrank ℝ N = 2) :
    Module.finrank ℝ
      (submoduleProduct N (⊤ : Submodule ℝ (Form 1))) = 5 := by
  obtain ⟨a, haLI, hspan⟩ :=
    exists_independent_linearPair_span_eq_of_finrank_two N hN
  rw [← hspan]
  exact finrank_submoduleProduct_span_pair_linear haLI

theorem finrank_linearCofactorCubicProduct_eq_nine
    (N : Submodule ℝ (Form 1)) (hN : Module.finrank ℝ N = 2) :
    Module.finrank ℝ
      (submoduleProduct N (⊤ : Submodule ℝ (Form 2))) = 9 := by
  obtain ⟨a, haLI, hspan⟩ :=
    exists_independent_linearPair_span_eq_of_finrank_two N hN
  rw [← hspan]
  exact finrank_submoduleProduct_span_pair_quadratic haLI

theorem finrank_linearCofactorQuarticProduct_le_fourteen
    (N : Submodule ℝ (Form 1)) (hN : Module.finrank ℝ N = 2) :
    Module.finrank ℝ
      (submoduleProduct N (⊤ : Submodule ℝ (Form 3))) ≤ 14 := by
  obtain ⟨a, haLI, hspan⟩ :=
    exists_independent_linearPair_span_eq_of_finrank_two N hN
  rw [← hspan]
  exact finrank_submoduleProduct_span_pair_cubic_le_fourteen haLI

/-- Associativity inclusion needed for products inside a two-linear-form
ideal: a quadratic already in `N S₁` remains in `N S₃` after multiplying
by an arbitrary quadric. -/
theorem formMul_mem_linearCofactorQuarticProduct
    (N : Submodule ℝ (Form 1)) {a : Form 2}
    (ha : a ∈ submoduleProduct N (⊤ : Submodule ℝ (Form 1)))
    (s : Form 2) :
    formMul a s ∈ submoduleProduct N (⊤ : Submodule ℝ (Form 3)) := by
  refine Submodule.span_induction
    (p := fun m _hm ↦ formMul m s ∈
      submoduleProduct N (⊤ : Submodule ℝ (Form 3))) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨x, rfl⟩
    have hprod : formMul (x.2 : Form 1) s ∈
        (⊤ : Submodule ℝ (Form 3)) := Submodule.mem_top
    have hmem := formMul_mem_submoduleProduct x.1.2 hprod
    convert hmem using 1
    apply Subtype.ext
    simp only [formMul]
    ring
  · simp
  · intro x y _hx _hy hx hy
    rw [formMul_add_left]
    exact Submodule.add_mem _ hx hy
  · intro c x _hx hx
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hx

/-- Every cubic in the flat presentation lies in the cubic part of the
ideal generated by its linear-cofactor space. -/
theorem flat22_cubicSpace_le_linearCofactorCubicProduct
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    L ≤ submoduleProduct
      (flat22PresentationLinearCofactorSpace L e q)
      (⊤ : Submodule ℝ (Form 2)) := by
  intro f hf
  obtain ⟨x, hx⟩ := hrange hf
  have hxP : x ∈ flat22PresentationPreimage L e q := by
    change flat22PresentationDegreeThreeMap e q x ∈ L
    rw [hx]
    exact hf
  have heMem := fixedLinearGenerator_mem_flat22PresentationLinearCofactorSpace
    L e q
  have hbMem : x.2 ∈ flat22PresentationLinearCofactorSpace L e q :=
    ⟨x, hxP, rfl⟩
  have hea := formMul_mem_submoduleProduct heMem
    (show x.1 ∈ (⊤ : Submodule ℝ (Form 2)) from Submodule.mem_top)
  have hbq := formMul_mem_submoduleProduct hbMem
    (show q ∈ (⊤ : Submodule ℝ (Form 2)) from Submodule.mem_top)
  rw [← hx]
  exact Submodule.add_mem _ hea (by
    convert hbq using 1
    apply Subtype.ext
    simp only [formMul]
    ring)

/-- A cubic in `N S₂` remains in `N S₃` after multiplication by a
linear form. -/
theorem formMul_mem_linearCofactorQuarticProduct_of_cubic
    (N : Submodule ℝ (Form 1)) {f : Form 3}
    (hf : f ∈ submoduleProduct N (⊤ : Submodule ℝ (Form 2)))
    (ell : Form 1) :
    formMul f ell ∈ submoduleProduct N
      (⊤ : Submodule ℝ (Form 3)) := by
  refine Submodule.span_induction
    (p := fun g _hg ↦ formMul g ell ∈
      submoduleProduct N (⊤ : Submodule ℝ (Form 3))) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨x, rfl⟩
    have hprod : formMul (x.2 : Form 2) ell ∈
        (⊤ : Submodule ℝ (Form 3)) := Submodule.mem_top
    have hmem := formMul_mem_submoduleProduct x.1.2 hprod
    convert hmem using 1
    apply Subtype.ext
    simp only [formMul]
    ring
  · simp
  · intro x y _hx _hy hx hy
    rw [formMul_add_left]
    exact Submodule.add_mem _ hx hy
  · intro c x _hx hx
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hx

/-- The four-dimensional cubic block obtained by multiplying the full
linear colon by `e`. -/
def flat22LinearColonCubicBlock
    (L : Submodule ℝ (Form 3)) (e : Form 1) : Submodule ℝ (Form 3) :=
  LinearMap.range ((formMulLeft (b := 2) e).domRestrict
    (flat22LinearColonQuadraticSection L e))

theorem flat22LinearColonCubicBlock_le
    (L : Submodule ℝ (Form 3)) (e : Form 1) :
    flat22LinearColonCubicBlock L e ≤ L := by
  rintro _ ⟨a, rfl⟩
  exact a.2

theorem finrank_flat22LinearColonCubicBlock_eq_four
    (L : Submodule ℝ (Form 3)) (e : Form 1)
    (he : e ≠ 0)
    (hcolon : Module.finrank ℝ
      (flat22LinearColonQuadraticSection L e) = 4) :
    Module.finrank ℝ (flat22LinearColonCubicBlock L e) = 4 := by
  rw [flat22LinearColonCubicBlock, LinearMap.finrank_range_of_inj]
  · exact hcolon
  · exact (formMulLeft_injective he).comp Subtype.val_injective

/-- A five-plane with four-dimensional `e`-colon block is generated by that
block and one complementary cubic. -/
theorem exists_flat22LinearColonCubicComplement
    (L : Submodule ℝ (Form 3)) (e : Form 1)
    (he : e ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (hcolon : Module.finrank ℝ
      (flat22LinearColonQuadraticSection L e) = 4) :
    ∃ f : Form 3, f ∈ L ∧ f ≠ 0 ∧
      L = flat22LinearColonCubicBlock L e ⊔ ℝ ∙ f := by
  let E := flat22LinearColonCubicBlock L e
  have hEle : E ≤ L := flat22LinearColonCubicBlock_le L e
  have hE : Module.finrank ℝ E = 4 :=
    finrank_flat22LinearColonCubicBlock_eq_four L e he hcolon
  have hne : E ≠ L := by
    intro hEq
    have := congrArg (fun W : Submodule ℝ (Form 3) ↦ Module.finrank ℝ W) hEq
    change Module.finrank ℝ E = Module.finrank ℝ L at this
    omega
  have hlt : E < L := lt_of_le_of_ne hEle hne
  obtain ⟨f, hfL, hfE⟩ := SetLike.exists_of_lt hlt
  have hf : f ≠ 0 := by
    intro hz
    apply hfE
    rw [hz]
    exact E.zero_mem
  have hsupLe : E ⊔ ℝ ∙ f ≤ L :=
    sup_le hEle ((Submodule.span_singleton_le_iff_mem f L).mpr hfL)
  have hspan : Module.finrank ℝ (ℝ ∙ f) = 1 :=
    finrank_span_singleton hf
  have hsupDim : Module.finrank ℝ
      ↑((E : Submodule ℝ (Form 3)) ⊔
        (ℝ ∙ f : Submodule ℝ (Form 3))) = 5 := by
    have hdis : Disjoint E (ℝ ∙ f : Submodule ℝ (Form 3)) :=
      Submodule.disjoint_span_singleton_of_notMem hfE
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E
      (ℝ ∙ f : Submodule ℝ (Form 3))
    rw [hdis.eq_bot, finrank_bot, hE, hspan] at hgrass
    omega
  refine ⟨f, hfL, hf, ?_⟩
  symm
  exact Submodule.eq_of_le_of_finrank_eq hsupLe (by rw [hsupDim, hL])

/-- The maximal-overlap persistence bound.  The four-dimensional colon
lies in the ideal of the two-dimensional presentation cofactor space `N`.
After choosing `L = eV ⊔ ℝf`, both `V S₂` and `f S₁` lie in the
at-most-fourteen-dimensional quartic piece `N S₃`.  Their Grassmann
intersection, multiplied by `e`, supplies exactly the overlap needed to
bound `e(V S₂) + f S₂` by seventeen.  This argument treats colon shadows
eight and nine uniformly. -/
theorem finrank_quadraticProduct_le_seventeen_of_flat22_maximalOverlap
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hoverlap : Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
      fixedQuadraticFactorBlock L q) = 4) :
    Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 17 := by
  let V := flat22LinearColonQuadraticSection L e
  let N := flat22PresentationLinearCofactorSpace L e q
  let A := submoduleProduct V (⊤ : Submodule ℝ (Form 2))
  let I := submoduleProduct N (⊤ : Submodule ℝ (Form 3))
  have hV : Module.finrank ℝ V = 4 :=
    finrank_flat22LinearColonQuadraticSection_eq_four_of_overlap_four
      L e q he hq hL heq hnoCommon hoverlap
  have hN : Module.finrank ℝ N = 2 :=
    finrank_flat22PresentationLinearCofactorSpace_eq_two_of_colon_four
      L e q he heq hL hrange hnoCommon hV
  have hVle : V ≤ submoduleProduct N
      (⊤ : Submodule ℝ (Form 1)) :=
    flat22LinearColon_le_cofactorProduct_of_overlap_four
      L e q he hq hL heq hrange hnoCommon hoverlap
  have hAle : A ≤ I := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact formMul_mem_linearCofactorQuarticProduct N (hVle x.1.2) x.2
  have hIdim : Module.finrank ℝ I ≤ 14 :=
    finrank_linearCofactorQuarticProduct_le_fourteen N hN
  have hcolon : Module.finrank ℝ
      (flat22LinearColonQuadraticSection L e) = 4 := hV
  obtain ⟨f, hfL, hf, hdecomp⟩ :=
    exists_flat22LinearColonCubicComplement L e he hL hcolon
  let B : Submodule ℝ (Form 4) :=
    LinearMap.range (formMulLeft (b := 1) f)
  have hLpoint : L ≤ submoduleProduct N
      (⊤ : Submodule ℝ (Form 2)) :=
    flat22_cubicSpace_le_linearCofactorCubicProduct L e q hrange
  have hBle : B ≤ I := by
    rintro _ ⟨ell, rfl⟩
    exact formMul_mem_linearCofactorQuarticProduct_of_cubic
      N (hLpoint hfL) ell
  have hB : Module.finrank ℝ B = 3 := by
    rw [show B = LinearMap.range (formMulLeft (b := 1) f) by rfl,
      LinearMap.finrank_range_of_inj, finrank_form_one]
    exact formMulLeft_injective hf
  let J := A ⊓ B
  have hsupABI : A ⊔ B ≤ I := sup_le hAle hBle
  have hsupABdim : Module.finrank ℝ ↑(A ⊔ B) ≤ 14 :=
    (Submodule.finrank_mono hsupABI).trans hIdim
  have hgrassAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hJlower : Module.finrank ℝ A + 3 ≤
      14 + Module.finrank ℝ J := by
    change Module.finrank ℝ A + 3 ≤
      14 + Module.finrank ℝ ↑(A ⊓ B)
    rw [hB] at hgrassAB
    omega
  let EA : Submodule ℝ (Form 5) :=
    LinearMap.range ((formMulLeft (b := 4) e).domRestrict A)
  let F : Submodule ℝ (Form 5) :=
    LinearMap.range (formMulLeft (b := 2) f)
  let EJ : Submodule ℝ (Form 5) :=
    LinearMap.range ((formMulLeft (b := 4) e).domRestrict J)
  have hEJle : EJ ≤ EA ⊓ F := by
    rintro _ ⟨g, rfl⟩
    constructor
    · exact ⟨⟨(g : Form 4), g.2.1⟩, rfl⟩
    · obtain ⟨ell, hell⟩ := g.2.2
      refine ⟨formMul e ell, ?_⟩
      change formMul f (formMul e ell) = formMul e (g : Form 4)
      rw [← hell]
      change formMul f (formMul e ell) = formMul e (formMul f ell)
      apply Subtype.ext
      simp only [formMul]
      ring
  have hEJ : Module.finrank ℝ EJ = Module.finrank ℝ J := by
    rw [show EJ = LinearMap.range
        ((formMulLeft (b := 4) e).domRestrict J) by rfl,
      LinearMap.finrank_range_of_inj]
    exact (formMulLeft_injective he).comp Subtype.val_injective
  have hinterLower : Module.finrank ℝ J ≤
      Module.finrank ℝ ↑(EA ⊓ F) := by
    rw [← hEJ]
    exact Submodule.finrank_mono hEJle
  have hEA : Module.finrank ℝ EA = Module.finrank ℝ A := by
    rw [show EA = LinearMap.range
        ((formMulLeft (b := 4) e).domRestrict A) by rfl,
      LinearMap.finrank_range_of_inj]
    exact (formMulLeft_injective he).comp Subtype.val_injective
  have hF : Module.finrank ℝ F = 6 := by
    rw [show F = LinearMap.range (formMulLeft (b := 2) f) by rfl,
      LinearMap.finrank_range_of_inj, finrank_form_two]
    exact formMulLeft_injective hf
  have hproductLe : submoduleProduct L
      (⊤ : Submodule ℝ (Form 2)) ≤ EA ⊔ F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hxdecomp : (x.1 : Form 3) ∈
        flat22LinearColonCubicBlock L e ⊔ ℝ ∙ f := by
      rw [← hdecomp]
      exact x.1.2
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hxdecomp
    obtain ⟨a, ha⟩ := hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hh
    have haA : formMul (a : Form 2) (x.2 : Form 2) ∈ A :=
      formMul_mem_submoduleProduct a.2 x.2.2
    have hea : formMul e (formMul (a : Form 2) (x.2 : Form 2)) ∈ EA :=
      ⟨⟨formMul (a : Form 2) (x.2 : Form 2), haA⟩, rfl⟩
    have hfs : formMul f (c • (x.2 : Form 2)) ∈ F := ⟨_, rfl⟩
    have hsum := Submodule.add_mem (EA ⊔ F)
      (show formMul e (formMul (a : Form 2) (x.2 : Form 2)) ∈ EA ⊔ F
        from (show EA ≤ EA ⊔ F from le_sup_left) hea)
      (show formMul f (c • (x.2 : Form 2)) ∈ EA ⊔ F
        from (show F ≤ EA ⊔ F from le_sup_right) hfs)
    have hprodEq : formMul (x.1 : Form 3) (x.2 : Form 2) =
        formMul e (formMul (a : Form 2) (x.2 : Form 2)) +
          formMul f (c • (x.2 : Form 2)) := by
      rw [← hgh, ← ha, ← hc]
      apply Subtype.ext
      simp only [formMulLeft,
        LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
        formMul, Submodule.coe_add, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul]
      ring
    change formMul (x.1 : Form 3) (x.2 : Form 2) ∈ EA ⊔ F
    rw [hprodEq]
    exact hsum
  have hgrassEF := Submodule.finrank_sup_add_finrank_inf_eq EA F
  have hsupEF : Module.finrank ℝ ↑(EA ⊔ F) ≤ 17 := by
    rw [hEA, hF] at hgrassEF
    omega
  exact (Submodule.finrank_mono hproductLe).trans hsupEF

/-- The honest sharp persistence statement required only when the actual CI
fixed blocks have maximal overlap four.  It asserts `11 → ≤ 17` under the
complete-intersection presentation hypotheses; no claim is made that the
canonical four-dimensional overlap section has shadow eight. -/
def HasFlat22ShadowElevenMaximalOverlapPersistence : Prop :=
  ∀ (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2),
    e ≠ 0 → q ≠ 0 →
    Module.finrank ℝ L = 5 →
    IsRelPrime (homogenizeForm e) (homogenizeForm q) →
    L ≤ LinearMap.range (flat22PresentationDegreeThreeMap e q) →
    ¬ CubicSubspaceHasCommonLinearFactor L →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11 →
    Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊓
        fixedQuadraticFactorBlock L q) = 4 →
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 17

/-- The maximal-overlap persistence predicate is unconditional.  In fact,
the point-ideal Grassmann argument above does not need the stated
eleven-dimensional first-shadow hypothesis. -/
theorem hasFlat22ShadowElevenMaximalOverlapPersistence :
    HasFlat22ShadowElevenMaximalOverlapPersistence := by
  intro L e q he hq hL heq hrange hnoCommon _hshadow hoverlap
  exact finrank_quadraticProduct_le_seventeen_of_flat22_maximalOverlap
    L e q he hq hL heq hrange hnoCommon hoverlap

/-- Weak generic persistence handles overlaps at most three, while the
direct normalized sharp statement handles maximal overlap four. -/
theorem coupled_budget_of_shadow_eleven_of_weakPersistence_of_maximalOverlapPersistence
    (hweak : HasGcdFreeFiveCubicShadowElevenWeakPersistence)
    (hmaximalPersistence : HasFlat22ShadowElevenMaximalOverlapPersistence)
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0) (hq : q ≠ 0)
    (hL : Module.finrank ℝ L = 5)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor L)
    (hshadow : Module.finrank ℝ
      (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 11) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤
      Module.finrank ℝ ↑(fixedLinearShadowBlock L e ⊔
        fixedQuadraticFactorBlock L q) + 5 := by
  let P := submoduleProduct L (⊤ : Submodule ℝ (Form 1))
  let A := submoduleProduct L (⊤ : Submodule ℝ (Form 2))
  let E := fixedLinearShadowBlock L e
  let Q := fixedQuadraticFactorBlock L q
  have hoverlap : Module.finrank ℝ ↑(E ⊓ Q) ≤ 4 := by
    exact finrank_fixedBlocks_overlap_le_four_of_coprime_of_noCommon
      L e q he hq hL heq hnoCommon
  have hE : Module.finrank ℝ E = Module.finrank ℝ P := by
    apply LinearMap.finrank_range_of_inj
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective he hxy
  have hQ : Module.finrank ℝ Q = 5 := by
    rw [show Q = LinearMap.range
        ((formMulRight (a := 3) q).domRestrict L) by rfl,
      LinearMap.finrank_range_of_inj]
    · exact hL
    · intro x y hxy
      apply Subtype.ext
      exact formMulRight_injective hq hxy
  by_cases hsmall : Module.finrank ℝ ↑(E ⊓ Q) ≤ 3
  · apply coupled_budget_of_shadow_eleven_of_overlap_le_three
      P A (E ⊔ Q) E Q rfl hE hQ hshadow
    · exact hweak L hL hnoCommon hshadow
    · exact hsmall
  · have hmax : Module.finrank ℝ ↑(E ⊓ Q) = 4 := by omega
    have hA : Module.finrank ℝ A ≤ 17 :=
      hmaximalPersistence L e q he hq hL heq hrange hnoCommon hshadow hmax
    exact coupled_budget_of_shadow_eleven_of_overlap_le_four
      P A (E ⊔ Q) E Q rfl hE hQ hshadow hA hoverlap

/-! ## Packaging the length-two alternatives -/

/-- A real-point model for a quadratic subspace. -/
def QuadraticSpaceHasRealPointModel (V : Submodule ℝ (Form 2)) : Prop :=
  ∃ a : Fin 2 → Form 1, LinearIndependent ℝ a ∧
    V ≤ submoduleProduct (Submodule.span ℝ (Set.range a))
      (⊤ : Submodule ℝ (Form 1))

/-- A conjugate-pair model, written over `ℂ`. -/
def QuadraticSpaceHasConjugatePairModel
    (V : Submodule ℝ (Form 2)) : Prop :=
  ∃ (rho₁ : Form 1 →ₗ[ℝ] ℂ) (rho₂ : Form 2 →ₗ[ℝ] ℂ)
      (e : Form 1),
    (∀ x y : Form 1,
      rho₂ (formMul x y) = rho₁ x * rho₁ y) ∧
    rho₁ e = 1 ∧ Function.Surjective rho₂ ∧
    V ≤ LinearMap.ker rho₂

/-- A tangent double-point model via value-and-directional-derivative
evaluation in the dual numbers. -/
def QuadraticSpaceHasTangentPointModel
    (V : Submodule ℝ (Form 2)) : Prop :=
  ∃ (rho₂ : Form 2 →ₗ[ℝ] DualNumber ℝ)
      (rho₄ : Form 4 →ₗ[ℝ] DualNumber ℝ),
    (∀ q s : Form 2,
      rho₄ (formMul q s) = rho₂ q * rho₂ s) ∧
    Function.Surjective rho₄ ∧ V ≤ LinearMap.ker rho₂

/-- The three real forms of a projective length-two scheme. -/
def QuadraticSpaceHasLengthTwoModel
    (V : Submodule ℝ (Form 2)) : Prop :=
  QuadraticSpaceHasRealPointModel V ∨
    QuadraticSpaceHasConjugatePairModel V ∨
    QuadraticSpaceHasTangentPointModel V

/-- Every displayed length-two model gives the required quadratic
prolongation bound. -/
theorem finrank_quadraticSecondProduct_le_fourteen_of_lengthTwoModel
    (V : Submodule ℝ (Form 2))
    (hmodel : QuadraticSpaceHasLengthTwoModel V) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 14 := by
  rcases hmodel with hreal | hnonreal | htangent
  · obtain ⟨a, haLI, hV⟩ := hreal
    exact finrank_quadraticSecondProduct_le_fourteen_of_le_linearPair
      V haLI hV
  · obtain ⟨rho₁, rho₂, e, hmul, he, hrho₂, hV⟩ := hnonreal
    have hbound :=
      finrank_quadraticSecondProduct_le_thirteen_of_nonrealEvaluation
        rho₁ rho₂ hmul e he hrho₂ Complex.finrank_real_complex V hV
    omega
  · obtain ⟨rho₂, rho₄, hmul, hrho₄, hV⟩ := htangent
    have hbound :=
      finrank_quadraticSecondProduct_le_thirteen_of_tangentEvaluation
        rho₂ rho₄ hmul hrho₄ V hV
    omega

/-- The exact remaining classification statement in the quadratic
Gotzmann equality case. -/
def HasQuadraticFourEightLengthTwoClassification : Prop :=
  ∀ V : Submodule ℝ (Form 2),
    Module.finrank ℝ V = 4 →
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8 →
    QuadraticSpaceHasLengthTwoModel V

/-- The length-two classification implies the honest `4,8` quadratic
prolongation theorem needed by the `d = 11` branch. -/
theorem finrank_quadraticSecondProduct_le_fourteen_of_four_eight
    (hclass : HasQuadraticFourEightLengthTwoClassification)
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4)
    (hshadow : Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) = 8) :
    Module.finrank ℝ
        (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 14 :=
  finrank_quadraticSecondProduct_le_fourteen_of_lengthTwoModel V
    (hclass V hV hshadow)

end TernarySextic
