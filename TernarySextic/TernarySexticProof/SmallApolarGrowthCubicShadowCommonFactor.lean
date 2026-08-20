import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannSix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Common-factor consequences of the coefficient recurrences in the
minimal cubic-shadow equality cases. -/

/-- Every cubic in a subspace is divisible by one fixed nonzero tagged
linear form. -/
def CubicSubspaceHasCommonLinearFactor
    (Q : Submodule ℝ (Form 3)) : Prop :=
  ∃ ell : Form 1, ell ≠ 0 ∧
    ∀ f : Form 3, f ∈ Q → ∃ h : Form 2, f = formMul ell h

/-- It suffices to factor every vector in a full reduced basis by the same
nonzero tagged linear form. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_basis
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (ell : Form 1) (hell : ell ≠ 0)
    (hfactor : ∀ i : D.index, ∃ h : Form 2,
      ((D.basis i).1 : Form 3) = formMul ell h) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  choose q hq using hfactor
  refine ⟨ell, hell, ?_⟩
  intro f hf
  let z : Q := ⟨f, hf⟩
  have hspan : Submodule.span ℝ (Set.range D.basis) = ⊤ := by
    apply D.basis_linearIndependent.span_eq_top_of_card_eq_finrank'
    simpa using D.index_card
  have hzmem : z ∈ Submodule.span ℝ (Set.range D.basis) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hzmem
  refine ⟨∑ i, c i • q i, ?_⟩
  have hcval := congrArg Q.subtype hc
  calc
    f = ∑ i, c i • ((D.basis i).1 : Form 3) := by
      simpa [z] using hcval.symm
    _ = ∑ i, c i • formMul ell (q i) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      rw [hq i]
    _ = formMul ell (∑ i, c i • q i) := by
      change (∑ i, c i • (formMulLeft (b := 2) ell) (q i)) =
        (formMulLeft (b := 2) ell) (∑ i, c i • q i)
      rw [map_sum]
      simp only [map_smul]

/-- The reduced basis in the hidden-coordinate equality case consists of
homogenizing-coordinate multiples of tagged quadratics. -/
theorem ReducedCubicShadowData.hasCommonLinearFactor_of_homogenizing
    {Q : Submodule ℝ (Form 3)} (D : ReducedCubicShadowData Q)
    (hshape : D.exponentSet = cubicExponentHomogenizingTriangle)
    (hcard : Module.finrank ℝ
        (submoduleProduct Q (⊤ : Submodule ℝ (Form 1))) =
      (cubicExponentShadow D.exponentSet).card) :
    CubicSubspaceHasCommonLinearFactor Q := by
  classical
  let q : D.index → Form 2 := fun i ↦
    ⟨(((D.basis i).1 : Form 3).1),
      D.homogenizing_basis_totalDegree_le_two hshape hcard i⟩
  have hbasisFactor : ∀ i : D.index,
      ((D.basis i).1 : Form 3) =
        formMul homogenizingLinearForm (q i) := by
    intro i
    apply Subtype.ext
    simp [q, formMul, homogenizingLinearForm]
  refine ⟨homogenizingLinearForm, homogenizingLinearForm_ne_zero, ?_⟩
  intro f hf
  let z : Q := ⟨f, hf⟩
  have hspan : Submodule.span ℝ (Set.range D.basis) = ⊤ := by
    apply D.basis_linearIndependent.span_eq_top_of_card_eq_finrank'
    simpa using D.index_card
  have hzmem : z ∈ Submodule.span ℝ (Set.range D.basis) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hzmem
  refine ⟨∑ i, c i • q i, ?_⟩
  have hcval := congrArg Q.subtype hc
  calc
    f = ∑ i, c i • ((D.basis i).1 : Form 3) := by
      simpa [z] using hcval.symm
    _ = ∑ i, c i • formMul homogenizingLinearForm (q i) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      rw [hbasisFactor i]
    _ = formMul homogenizingLinearForm (∑ i, c i • q i) := by
      change (∑ i, c i •
          (formMulLeft (b := 2) homogenizingLinearForm) (q i)) =
        (formMulLeft (b := 2) homogenizingLinearForm) (∑ i, c i • q i)
      rw [map_sum]
      simp only [map_smul]

end TernarySextic
