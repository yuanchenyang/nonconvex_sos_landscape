import TernarySextic.TernarySexticProof.FlatRankOneStandardPoint

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! # Visible-linear growth at the standard point

Multiplication by the two visible coordinates takes a leading exponent in
tagged degree `d` to one of its two visible successors in degree `d + 1`.
Selecting one product for every distinct successor embeds the visible shadow
in the product with the degree-one standard-point ideal. -/

/-- Add one to a selected visible exponent. -/
def visibleExponentSuccessor {d : ℕ}
    (s : BoundedExponentPair d) (j : Fin 2) :
    BoundedExponentPair (d + 1) :=
  ⟨fun i ↦
      ⟨(s.1 i).val + if i = j then 1 else 0, by
        have hi := (s.1 i).isLt
        by_cases hij : i = j
        · simp [hij]
          omega
        · simp [hij]⟩,
    by
      have hs := s.2
      simp only [Fin.sum_univ_two] at hs ⊢
      fin_cases j <;> simp <;> omega⟩

@[simp] theorem visibleExponentSuccessor_val {d : ℕ}
    (s : BoundedExponentPair d) (j i : Fin 2) :
    ((visibleExponentSuccessor s j).1 i).val =
      (s.1 i).val + if i = j then 1 else 0 := by
  rfl

/-- The shadow obtained using only the two linear forms vanishing at the
standard point. -/
def visibleExponentShadow {d : ℕ}
    (S : Finset (BoundedExponentPair d)) :
    Finset (BoundedExponentPair (d + 1)) :=
  S.image (fun s ↦ visibleExponentSuccessor s 0) ∪
    S.image (fun s ↦ visibleExponentSuccessor s 1)

theorem formMul_visibleVariable_ne_zero
    {d : ℕ} {f : Form d} (hf : f ≠ 0) (j : Fin 2) :
    formMul f (variableLinearForm j) ≠ 0 := by
  intro hzero
  apply hf
  apply formMulRight_injective (variableLinearForm_ne_zero j)
  simpa using hzero

theorem lexDegree_formMul_visibleVariable
    {d : ℕ} (f : Form d) (hf : f ≠ 0) (j : Fin 2) :
    MonomialOrder.lex.degree (formMul f (variableLinearForm j)).1 =
      MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  calc
    MonomialOrder.lex.degree (formMul f (variableLinearForm j)).1 =
        MonomialOrder.lex.degree f.1 +
          MonomialOrder.lex.degree (MvPolynomial.X j) := by
      exact MonomialOrder.lex.degree_mul hfval
        (MvPolynomial.X_ne_zero (R := ℝ) j)
    _ = MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
      rw [MonomialOrder.degree_X]

theorem formLeadingExponent_formMul_visibleVariable
    {d : ℕ} (f : Form d) (hf : f ≠ 0) (j : Fin 2) :
    formLeadingExponent
        (formMul f (variableLinearForm j))
        (formMul_visibleVariable_ne_zero hf j) =
      visibleExponentSuccessor (formLeadingExponent f hf) j := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val, visibleExponentSuccessor_val,
    formLeadingExponent_val,
    lexDegree_formMul_visibleVariable f hf j]
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

/-- A leading-exponent basis gives a visible shadow no larger than the
product with the degree-one ideal of the standard point. -/
theorem exists_visibleExponentSet_card_and_shadow_le_standardPointProduct
    {d : ℕ} (Q : Submodule ℝ (Form d)) :
    ∃ E : Finset (BoundedExponentPair d),
      E.card = Module.finrank ℝ Q ∧
      (visibleExponentShadow E).card ≤
        Module.finrank ℝ
          (submoduleProduct Q
            (LinearMap.ker (standardPointEvaluation 1))) := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree_degree Q
  let lead : S → BoundedExponentPair d := fun q ↦
    formLeadingExponent q.1.1 (hSne q.1 q.2)
  let E : Finset (BoundedExponentPair d) := Finset.univ.image lead
  have hleadInjective : Function.Injective lead := by
    intro q r hqr
    apply Subtype.ext
    apply hSdegree q.2 r.2
    apply Finsupp.ext
    intro i
    have hi := congrArg
      (fun s : BoundedExponentPair d ↦ ((s.1 i).val)) hqr
    simpa [lead, formLeadingExponent_val] using hi
  have hEcard : E.card = Module.finrank ℝ Q := by
    dsimp only [E]
    rw [Finset.card_image_of_injective Finset.univ hleadInjective]
    simpa only [Finset.card_univ, Fintype.card_coe] using hScard
  let P := submoduleProduct Q
    (LinearMap.ker (standardPointEvaluation 1))
  have hshadowWitness :
      ∀ t : visibleExponentShadow E,
        ∃ (f : Form (d + 1)) (hf : f ≠ 0),
          f ∈ P ∧ formLeadingExponent f hf = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hx | hy
    · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hx
      obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
      let f : Form (d + 1) := formMul q.1.1 (variableLinearForm 0)
      have hqne : (q.1.1 : Form d) ≠ 0 := hSne q.1 q.2
      let hf : f ≠ 0 := formMul_visibleVariable_ne_zero hqne 0
      refine ⟨f, hf, ?_, ?_⟩
      · exact formMul_mem_submoduleProduct q.1.2
          (LinearMap.mem_ker.mpr
            (standardPointEvaluation_variableLinearForm 0))
      · calc
          formLeadingExponent f hf =
              visibleExponentSuccessor
                (formLeadingExponent q.1.1 hqne) 0 := by
            simpa [f] using
              (formLeadingExponent_formMul_visibleVariable q.1.1 hqne 0)
          _ = visibleExponentSuccessor s 0 := by
            simpa [lead] using
              congrArg (fun a ↦ visibleExponentSuccessor a 0) hqs
          _ = t.1 := hst
    · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
      let f : Form (d + 1) := formMul q.1.1 (variableLinearForm 1)
      have hqne : (q.1.1 : Form d) ≠ 0 := hSne q.1 q.2
      let hf : f ≠ 0 := formMul_visibleVariable_ne_zero hqne 1
      refine ⟨f, hf, ?_, ?_⟩
      · exact formMul_mem_submoduleProduct q.1.2
          (LinearMap.mem_ker.mpr
            (standardPointEvaluation_variableLinearForm 1))
      · calc
          formLeadingExponent f hf =
              visibleExponentSuccessor
                (formLeadingExponent q.1.1 hqne) 1 := by
            simpa [f] using
              (formLeadingExponent_formMul_visibleVariable q.1.1 hqne 1)
          _ = visibleExponentSuccessor s 1 := by
            simpa [lead] using
              congrArg (fun a ↦ visibleExponentSuccessor a 1) hqs
          _ = t.1 := hst
  choose f hf hmem hleading using hshadowWitness
  have hdegreeInjective : Function.Injective
      (fun t : visibleExponentShadow E ↦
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
  let g : visibleExponentShadow E → P :=
    fun t ↦ ⟨f t, hmem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  have hcardLe : Fintype.card (visibleExponentShadow E) ≤
      Module.finrank ℝ P := by
    calc
      Fintype.card (visibleExponentShadow E) =
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range g)) :=
        (finrank_span_eq_card hLIg).symm
      _ ≤ Module.finrank ℝ P :=
        (Submodule.span ℝ (Set.range g)).finrank_le
  refine ⟨E, hEcard, ?_⟩
  simpa [P] using hcardLe

/-! The three finite visible-shadow growth bounds used in degrees three,
four, and five. -/

theorem visibleExponentShadow_three_card_ge_seven :
    ∀ S : Finset (BoundedExponentPair 3),
      5 ≤ S.card → 7 ≤ (visibleExponentShadow S).card := by
  decide

theorem visibleExponentShadow_four_card_ge_fifteen :
    ∀ S : Finset (BoundedExponentPair 4),
      12 ≤ S.card → 15 ≤ (visibleExponentShadow S).card := by
  have hthree : ∀ T :
      {T : Finset (BoundedExponentPair 4) //
        T ∈ Finset.powersetCard 3
          (Finset.univ : Finset (BoundedExponentPair 4))},
      15 ≤ (visibleExponentShadow (Finset.univ \ T.1)).card := by
    decide
  intro S hS
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  have hTuniv : T ⊆ (Finset.univ : Finset (BoundedExponentPair 4)) :=
    Finset.subset_univ T
  have hcompcard : (Finset.univ \ T).card = 3 := by
    rw [Finset.card_sdiff]
    have hinter : T ∩ (Finset.univ : Finset (BoundedExponentPair 4)) = T := by
      ext x
      simp
    rw [hinter]
    have huniv : (Finset.univ : Finset (BoundedExponentPair 4)).card = 15 := by
      decide
    omega
  have hcompmem : Finset.univ \ T ∈
      Finset.powersetCard 3
        (Finset.univ : Finset (BoundedExponentPair 4)) := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset, hcompcard⟩
  have hshadowT : 15 ≤ (visibleExponentShadow T).card := by
    have h := hthree ⟨Finset.univ \ T, hcompmem⟩
    have hdouble :
        Finset.univ \ (Finset.univ \ T) = T := by
      ext x
      simp
    simpa [hdouble] using h
  exact hshadowT.trans (Finset.card_le_card (by
    dsimp [visibleExponentShadow]
    exact Finset.union_subset_union
      (Finset.image_subset_image hTS)
      (Finset.image_subset_image hTS)))

theorem visibleExponentShadow_five_card_ge_twentyFive :
    ∀ S : Finset (BoundedExponentPair 5),
      20 ≤ S.card → 25 ≤ (visibleExponentShadow S).card := by
  have hone : ∀ T :
      {T : Finset (BoundedExponentPair 5) //
        T ∈ Finset.powersetCard 1
          (Finset.univ : Finset (BoundedExponentPair 5))},
      25 ≤ (visibleExponentShadow (Finset.univ \ T.1)).card := by
    decide
  intro S hS
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  have hTuniv : T ⊆ (Finset.univ : Finset (BoundedExponentPair 5)) :=
    Finset.subset_univ T
  have hcompcard : (Finset.univ \ T).card = 1 := by
    rw [Finset.card_sdiff]
    have hinter : T ∩ (Finset.univ : Finset (BoundedExponentPair 5)) = T := by
      ext x
      simp
    rw [hinter]
    have huniv : (Finset.univ : Finset (BoundedExponentPair 5)).card = 21 := by
      decide
    omega
  have hcompmem : Finset.univ \ T ∈
      Finset.powersetCard 1
        (Finset.univ : Finset (BoundedExponentPair 5)) := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset, hcompcard⟩
  have hshadowT : 25 ≤ (visibleExponentShadow T).card := by
    have h := hone ⟨Finset.univ \ T, hcompmem⟩
    have hdouble :
        Finset.univ \ (Finset.univ \ T) = T := by
      ext x
      simp
    simpa [hdouble] using h
  exact hshadowT.trans (Finset.card_le_card (by
    dsimp [visibleExponentShadow]
    exact Finset.union_subset_union
      (Finset.image_subset_image hTS)
      (Finset.image_subset_image hTS)))

theorem finrank_standardPointVisibleProduct_degree_three_ge_seven
    (Q : Submodule ℝ (Form 3))
    (hQ : 5 ≤ Module.finrank ℝ Q) :
    7 ≤ Module.finrank ℝ
      (submoduleProduct Q
        (LinearMap.ker (standardPointEvaluation 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_visibleExponentSet_card_and_shadow_le_standardPointProduct Q
  exact (visibleExponentShadow_three_card_ge_seven E (by omega)).trans
    hshadow

theorem finrank_standardPointVisibleProduct_degree_four_ge_fifteen
    (Q : Submodule ℝ (Form 4))
    (hQ : 12 ≤ Module.finrank ℝ Q) :
    15 ≤ Module.finrank ℝ
      (submoduleProduct Q
        (LinearMap.ker (standardPointEvaluation 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_visibleExponentSet_card_and_shadow_le_standardPointProduct Q
  exact (visibleExponentShadow_four_card_ge_fifteen E (by omega)).trans
    hshadow

theorem finrank_standardPointVisibleProduct_degree_five_ge_twentyFive
    (Q : Submodule ℝ (Form 5))
    (hQ : 20 ≤ Module.finrank ℝ Q) :
    25 ≤ Module.finrank ℝ
      (submoduleProduct Q
        (LinearMap.ker (standardPointEvaluation 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_visibleExponentSet_card_and_shadow_le_standardPointProduct Q
  exact (visibleExponentShadow_five_card_ge_twentyFive E (by omega)).trans
    hshadow

end TernarySextic
