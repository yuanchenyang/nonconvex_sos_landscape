import TernarySextic.TernarySexticProof.EssentialVariables

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

private theorem exists_basis_span_of_finrank_eq
    {n : ℕ} (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = n) :
    ∃ w : Fin n → Form 1,
      LinearIndependent ℝ w ∧
      W = Submodule.span ℝ (Set.range w) := by
  let b : Module.Basis (Fin n) ℝ W :=
    Module.finBasisOfFinrankEq ℝ W hW
  let w : Fin n → Form 1 := fun i ↦ (b i).1
  have hwLI : LinearIndependent ℝ w :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hle : Submodule.span ℝ (Set.range w) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b i).2
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) =
      Module.finrank ℝ W := by
    rw [finrank_span_eq_card hwLI, hW]
    simp
  exact ⟨w, hwLI, (Submodule.eq_of_le_of_finrank_eq hle hdim).symm⟩

private theorem exists_span_singleton_of_finrank_eq_one
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 1) :
    ∃ x : Form 1, W = ℝ ∙ x := by
  obtain ⟨w, _hwLI, hspan⟩ :=
    exists_basis_span_of_finrank_eq W hW
  refine ⟨w 0, hspan.trans ?_⟩
  rw [Submodule.span_range_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact le_rfl
  · exact le_iSup (fun i : Fin 1 ↦ ℝ ∙ w i) 0

private theorem exists_span_pair_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    ∃ x y : Form 1, W = (ℝ ∙ x) ⊔ (ℝ ∙ y) := by
  obtain ⟨w, _hwLI, hspan⟩ :=
    exists_basis_span_of_finrank_eq W hW
  refine ⟨w 0, w 1, hspan.trans ?_⟩
  rw [Submodule.span_range_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le
      (le_iSup (fun i : Fin 2 ↦ ℝ ∙ w i) 0)
      (le_iSup (fun i : Fin 2 ↦ ℝ ∙ w i) 1)

/-- Cubics in a one-dimensional space of linear forms span at most one
dimension. -/
theorem finrank_binaryCubics_le_one_of_finrank_eq_one
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 1) :
    Module.finrank ℝ (binaryCubics W) ≤ 1 := by
  obtain ⟨x, rfl⟩ := exists_span_singleton_of_finrank_eq_one W hW
  unfold binaryCubics binaryQuadrics
  rw [submoduleProduct_span_singleton,
    submoduleProduct_span_singleton]
  by_cases hcube : formMul x (formMul x x) = 0
  · rw [hcube]
    change Module.finrank ℝ (ℝ ∙ (0 : Form 3)) ≤ 1
    rw [Submodule.span_zero_singleton]
    simp
  · rw [finrank_span_singleton hcube]

private theorem mem_span_pair_decompose
    {x y a : Form 1} (ha : a ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y)) :
    ∃ r s : ℝ, a = r • x + s • y := by
  rcases Submodule.mem_sup.mp ha with ⟨rx, hrx, sy, hsy, hrs⟩
  rcases Submodule.mem_span_singleton.mp hrx with ⟨r, hr⟩
  rcases Submodule.mem_span_singleton.mp hsy with ⟨s, hs⟩
  refine ⟨r, s, ?_⟩
  rw [← hrs, ← hr, ← hs]

private def binaryCubicBasisCandidate (x y : Form 1) : Fin 4 → Form 3
  | 0 => formMul x (formMul x x)
  | 1 => formMul x (formMul x y)
  | 2 => formMul x (formMul y y)
  | 3 => formMul y (formMul y y)

private theorem triple_product_mem_binaryCubicBasisSpan
    (x y a b c : Form 1)
    (ha : a ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y))
    (hb : b ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y))
    (hc : c ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y)) :
    formMul a (formMul b c) ∈
      Submodule.span ℝ (Set.range (binaryCubicBasisCandidate x y)) := by
  obtain ⟨ra, sa, rfl⟩ := mem_span_pair_decompose ha
  obtain ⟨rb, sb, rfl⟩ := mem_span_pair_decompose hb
  obtain ⟨rc, sc, rfl⟩ := mem_span_pair_decompose hc
  let m := binaryCubicBasisCandidate x y
  have hm (i : Fin 4) : m i ∈ Submodule.span ℝ (Set.range m) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hcomb :
      (ra * rb * rc) • m 0 +
        (ra * rb * sc + ra * sb * rc + sa * rb * rc) • m 1 +
        (ra * sb * sc + sa * rb * sc + sa * sb * rc) • m 2 +
        (sa * sb * sc) • m 3 ∈
          Submodule.span ℝ (Set.range m) := by
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hm 0))
          (Submodule.smul_mem _ _ (hm 1)))
        (Submodule.smul_mem _ _ (hm 2)))
      (Submodule.smul_mem _ _ (hm 3))
  have heq :
      formMul (ra • x + sa • y)
          (formMul (rb • x + sb • y) (rc • x + sc • y)) =
        (ra * rb * rc) • m 0 +
        (ra * rb * sc + ra * sb * rc + sa * rb * rc) • m 1 +
        (ra * sb * sc + sa * rb * sc + sa * sb * rc) • m 2 +
        (sa * sb * sc) • m 3 := by
    apply Subtype.ext
    simp [m, binaryCubicBasisCandidate, formMul,
      MvPolynomial.smul_eq_C_mul]
    ring
  rw [heq]
  exact hcomb

private theorem binaryCubics_span_le_four_of_span_pair
    (x y : Form 1) :
    binaryCubics ((ℝ ∙ x) ⊔ (ℝ ∙ y)) ≤
      Submodule.span ℝ (Set.range (binaryCubicBasisCandidate x y)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨aq, rfl⟩
  have hqle : binaryQuadrics ((ℝ ∙ x) ⊔ (ℝ ∙ y)) ≤
      (Submodule.span ℝ
        (Set.range (binaryCubicBasisCandidate x y))).comap
        (formMulLeft (b := 2) (aq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨bc, rfl⟩
    exact triple_product_mem_binaryCubicBasisSpan x y
      (aq.1 : Form 1) (bc.1 : Form 1) (bc.2 : Form 1)
      aq.1.2 bc.1.2 bc.2.2
  exact hqle aq.2.2

/-- Cubics in a two-dimensional space of linear forms span at most four
dimensions. -/
theorem finrank_binaryCubics_le_four_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryCubics W) ≤ 4 := by
  obtain ⟨x, y, rfl⟩ := exists_span_pair_of_finrank_eq_two W hW
  let m := binaryCubicBasisCandidate x y
  have hle : binaryCubics ((ℝ ∙ x) ⊔ (ℝ ∙ y)) ≤
      Submodule.span ℝ (Set.range m) :=
    binaryCubics_span_le_four_of_span_pair x y
  have hdimLe := Submodule.finrank_mono hle
  have hspanLe : Module.finrank ℝ (Submodule.span ℝ (Set.range m)) ≤ 4 := by
    have hcard := finrank_span_le_card (R := ℝ) (M := Form 3)
      (Set.range m)
    have hrangeCard : (Set.range m).toFinset.card ≤ 4 := by
      convert Fintype.card_range_le m using 1
      rw [Set.toFinset_card]
    exact hcard.trans hrangeCard
  exact hdimLe.trans hspanLe

/-- One essential variable forces middle apolar rank at most one. -/
theorem apolarHilbertValue_three_three_le_one_of_hilbert_one_eq_one
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 1) :
    apolarHilbertValue lambda 3 3 ≤ 1 := by
  apply (apolarHilbertValue_three_three_le_essentialCubics lambda).trans
  apply finrank_binaryCubics_le_one_of_finrank_eq_one
  rw [finrank_essentialLinearSpace, h1]

/-- Two essential variables force middle apolar rank at most four. -/
theorem apolarHilbertValue_three_three_le_four_of_hilbert_one_eq_two
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2) :
    apolarHilbertValue lambda 3 3 ≤ 4 := by
  apply (apolarHilbertValue_three_three_le_essentialCubics lambda).trans
  apply finrank_binaryCubics_le_four_of_finrank_eq_two
  rw [finrank_essentialLinearSpace, h1]

end TernarySextic
