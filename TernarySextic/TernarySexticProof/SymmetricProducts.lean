import TernarySextic.TernarySexticProof.ProductSpaces

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Elementary distributivity for the finite-dimensional product spaces used
in the common-factor normal forms. -/

theorem submoduleProduct_sup_left
    {a b : ℕ} (H H' : Submodule ℝ (Form a))
    (K : Submodule ℝ (Form b)) :
    submoduleProduct (H ⊔ H') K =
      submoduleProduct H K ⊔ submoduleProduct H' K := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp x.1.2 with ⟨h, hh, h', hh', hx⟩
    have heq : formMul (x.1 : Form a) (x.2 : Form b) =
        formMul h (x.2 : Form b) + formMul h' (x.2 : Form b) := by
      rw [← hx]
      exact formMul_add_left h h' (x.2 : Form b)
    change formMul (x.1 : Form a) (x.2 : Form b) ∈
      submoduleProduct H K ⊔ submoduleProduct H' K
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left
        (formMul_mem_submoduleProduct hh x.2.2))
      (Submodule.mem_sup_right
        (formMul_mem_submoduleProduct hh' x.2.2))
  · exact sup_le
      (submoduleProduct_mono le_sup_left le_rfl)
      (submoduleProduct_mono le_sup_right le_rfl)

theorem submoduleProduct_sup_right
    {a b : ℕ} (H : Submodule ℝ (Form a))
    (K K' : Submodule ℝ (Form b)) :
    submoduleProduct H (K ⊔ K') =
      submoduleProduct H K ⊔ submoduleProduct H K' := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp x.2.2 with ⟨k, hk, k', hk', hx⟩
    have heq : formMul (x.1 : Form a) (x.2 : Form b) =
        formMul (x.1 : Form a) k + formMul (x.1 : Form a) k' := by
      rw [← hx]
      exact formMul_add_right (x.1 : Form a) k k'
    change formMul (x.1 : Form a) (x.2 : Form b) ∈
      submoduleProduct H K ⊔ submoduleProduct H K'
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left
        (formMul_mem_submoduleProduct x.1.2 hk))
      (Submodule.mem_sup_right
        (formMul_mem_submoduleProduct x.1.2 hk'))
  · exact sup_le
      (submoduleProduct_mono le_rfl le_sup_left)
      (submoduleProduct_mono le_rfl le_sup_right)

/-- Quadrics in a chosen subspace of linear forms. -/
def binaryQuadrics (W : Submodule ℝ (Form 1)) :
    Submodule ℝ (Form 2) := submoduleProduct W W

/-- Cubics in a chosen subspace of linear forms. -/
def binaryCubics (W : Submodule ℝ (Form 1)) :
    Submodule ℝ (Form 3) := submoduleProduct W (binaryQuadrics W)

theorem formMul_mem_binaryQuadrics
    {W : Submodule ℝ (Form 1)} {x y : Form 1}
    (hx : x ∈ W) (hy : y ∈ W) :
    formMul x y ∈ binaryQuadrics W :=
  formMul_mem_submoduleProduct hx hy

theorem formMul_mem_binaryCubics
    {W : Submodule ℝ (Form 1)} {x : Form 1} {q : Form 2}
    (hx : x ∈ W) (hq : q ∈ binaryQuadrics W) :
    formMul x q ∈ binaryCubics W :=
  formMul_mem_submoduleProduct hx hq

theorem submoduleProduct_span_singleton
    {a b : ℕ} (f : Form a) (g : Form b) :
    submoduleProduct (ℝ ∙ f) (ℝ ∙ g) = ℝ ∙ formMul f g := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_span_singleton.mp x.1.2 with ⟨r, hr⟩
    rcases Submodule.mem_span_singleton.mp x.2.2 with ⟨s, hs⟩
    change formMul (x.1 : Form a) (x.2 : Form b) ∈ ℝ ∙ formMul f g
    rw [← hr, ← hs, formMul_smul_left, formMul_smul_right]
    rw [smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le]
    intro q hq
    rcases hq with rfl
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f)
      (Submodule.mem_span_singleton_self g)

theorem submoduleProduct_span_singleton_top_eq_range
    {a b : ℕ} (f : Form a) :
    submoduleProduct (ℝ ∙ f) (⊤ : Submodule ℝ (Form b)) =
      LinearMap.range (formMulLeft (b := b) f) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_span_singleton.mp x.1.2 with ⟨r, hr⟩
    refine ⟨r • (x.2 : Form b), ?_⟩
    change formMul f (r • (x.2 : Form b)) =
      formMul (x.1 : Form a) (x.2 : Form b)
    rw [formMul_smul_right, ← hr, formMul_smul_left]
  · rintro _ ⟨g, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f) (by simp)

end TernarySextic
