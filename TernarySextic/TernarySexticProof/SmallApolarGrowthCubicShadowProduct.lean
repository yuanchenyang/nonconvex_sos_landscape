import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Select one quartic product for every leading-monomial shadow exponent. -/

/-- The combinatorial shadow of a leading-exponent basis embeds as a
linearly independent family in the linear product of the cubic subspace. -/
theorem exists_cubicExponentSet_card_and_shadow_le_product
    (Q : Submodule ℝ (Form 3)) :
    ∃ E : Finset CubicExponent,
      E.card = Module.finrank ℝ Q ∧
      (cubicExponentShadow E).card ≤
        Module.finrank ℝ
          (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree Q
  let lead : S → CubicExponent := fun q ↦
    cubicLeadingExponent q.1.1 (hSne q.1 q.2)
  let E : Finset CubicExponent := Finset.univ.image lead
  have hleadInjective : Function.Injective lead := by
    intro q r hqr
    apply Subtype.ext
    apply hSdegree q.2 r.2
    apply Finsupp.ext
    intro i
    have hi := congrArg
      (fun s : CubicExponent ↦ ((s.1 i).val)) hqr
    simpa [lead, cubicLeadingExponent_val] using hi
  have hEcard : E.card = Module.finrank ℝ Q := by
    dsimp only [E]
    rw [Finset.card_image_of_injective Finset.univ hleadInjective]
    simpa using hScard
  let P := submoduleProduct Q (⊤ : Submodule ℝ (Form 1))
  have hshadowWitness :
      ∀ t : (cubicExponentShadow E),
        ∃ (f : Form 4) (hf : f ≠ 0),
          f ∈ P ∧ formLeadingExponent f hf = t.1 := by
    intro t
    rcases Finset.mem_union.mp t.2 with hzx | hy
    · rcases Finset.mem_union.mp hzx with hz | hx
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hz
        obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
        let f : Form 4 := formMul q.1.1 homogenizingLinearForm
        have hqne : (q.1.1 : Form 3) ≠ 0 := hSne q.1 q.2
        let hf : f ≠ 0 := formMul_homogenizing_ne_zero hqne
        refine ⟨f, hf, ?_, ?_⟩
        · exact formMul_mem_submoduleProduct q.1.2 (by simp)
        · calc
            formLeadingExponent f hf =
                cubicExponentHomogenizingSuccessor
                  (cubicLeadingExponent q.1.1 hqne) := by
              simpa [f] using
                (cubicLeadingExponent_formMul_homogenizing q.1.1 hqne)
            _ = cubicExponentHomogenizingSuccessor s := by
              simpa [lead] using
                congrArg cubicExponentHomogenizingSuccessor hqs
            _ = t.1 := hst
      · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hx
        obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
        let f : Form 4 := formMul q.1.1 (variableLinearForm 0)
        have hqne : (q.1.1 : Form 3) ≠ 0 := hSne q.1 q.2
        let hf : f ≠ 0 := formMul_variable_ne_zero hqne 0
        refine ⟨f, hf, ?_, ?_⟩
        · exact formMul_mem_submoduleProduct q.1.2 (by simp)
        · calc
            formLeadingExponent f hf =
                cubicExponentVariableSuccessor
                  (cubicLeadingExponent q.1.1 hqne) 0 := by
              simpa [f] using
                (cubicLeadingExponent_formMul_variable q.1.1 hqne 0)
            _ = cubicExponentVariableSuccessor s 0 := by
              simpa [lead] using
                congrArg (fun a ↦ cubicExponentVariableSuccessor a 0) hqs
            _ = t.1 := hst
    · obtain ⟨s, hsE, hst⟩ := Finset.mem_image.mp hy
      obtain ⟨q, _hq, hqs⟩ := Finset.mem_image.mp hsE
      let f : Form 4 := formMul q.1.1 (variableLinearForm 1)
      have hqne : (q.1.1 : Form 3) ≠ 0 := hSne q.1 q.2
      let hf : f ≠ 0 := formMul_variable_ne_zero hqne 1
      refine ⟨f, hf, ?_, ?_⟩
      · exact formMul_mem_submoduleProduct q.1.2 (by simp)
      · calc
          formLeadingExponent f hf =
              cubicExponentVariableSuccessor
                (cubicLeadingExponent q.1.1 hqne) 1 := by
            simpa [f] using
              (cubicLeadingExponent_formMul_variable q.1.1 hqne 1)
          _ = cubicExponentVariableSuccessor s 1 := by
            simpa [lead] using
              congrArg (fun a ↦ cubicExponentVariableSuccessor a 1) hqs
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
  let g : (cubicExponentShadow E) → P :=
    fun t ↦ ⟨f t, hmem t⟩
  have hLIg : LinearIndependent ℝ g := by
    apply LinearIndependent.of_comp P.subtype
    simpa [g] using hLI
  have hcardLe : Fintype.card (cubicExponentShadow E) ≤
      Module.finrank ℝ P := by
    calc
      Fintype.card (cubicExponentShadow E) =
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range g)) :=
        (finrank_span_eq_card hLIg).symm
      _ ≤ Module.finrank ℝ P :=
        (Submodule.span ℝ (Set.range g)).finrank_le
  refine ⟨E, hEcard, ?_⟩
  simpa [P] using hcardLe

/-! Numerical Macaulay shadow bounds needed below middle degree. -/
theorem finrank_submoduleProduct_cubic_linears_ge_fourteen_of_finrank_nine
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 9) :
    14 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_cubicExponentSet_card_and_shadow_le_product Q
  exact (cubicExponentShadow_card_ge_fourteen_of_card_nine E
    (hEcard.trans hQ)).trans hshadow

theorem finrank_submoduleProduct_cubic_linears_ge_thirteen_of_finrank_eight
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 8) :
    13 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_cubicExponentSet_card_and_shadow_le_product Q
  exact (cubicExponentShadow_card_ge_thirteen_of_card_eight E
    (hEcard.trans hQ)).trans hshadow

theorem finrank_submoduleProduct_cubic_linears_ge_twelve_of_finrank_seven
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 7) :
    12 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_cubicExponentSet_card_and_shadow_le_product Q
  exact (cubicExponentShadow_card_ge_twelve_of_card_seven E
    (hEcard.trans hQ)).trans hshadow

theorem finrank_submoduleProduct_cubic_linears_ge_ten_of_finrank_six
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 6) :
    10 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_cubicExponentSet_card_and_shadow_le_product Q
  exact (cubicExponentShadow_card_ge_ten_of_card_six E
    (hEcard.trans hQ)).trans hshadow

theorem finrank_submoduleProduct_cubic_linears_ge_nine_of_finrank_five
    (Q : Submodule ℝ (Form 3))
    (hQ : Module.finrank ℝ Q = 5) :
    9 ≤ Module.finrank ℝ
      (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_cubicExponentSet_card_and_shadow_le_product Q
  exact (cubicExponentShadow_card_ge_nine_of_card_five E
    (hEcard.trans hQ)).trans hshadow

end TernarySextic
