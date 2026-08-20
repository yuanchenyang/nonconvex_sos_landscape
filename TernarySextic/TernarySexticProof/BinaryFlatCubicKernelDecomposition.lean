import TernarySextic.TernarySexticProof.BinaryApolarGrowth

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Splitting the binary cubic apolar kernel

When the first apolar Hilbert value is two, the degree-one apolar kernel is
the missing linear variable and `essentialLinearSpace` is a complementary
binary plane.  The lemmas below first establish the decomposition needed for
the binary complete-intersection calculation without making a dimension
assumption: every cubic is a sum of a cubic having a degree-one apolar factor
and a cubic in the essential variables.  Intersecting with the degree-three
apolar kernel then gives the corresponding exact kernel decomposition.

This is the homogeneous algebra input for the remaining analysis of cubic
coefficient syzygies.  In the flat `(2,2)` case the second summand is generated
by a binary quadratic times the binary plane; in the flat `(3,3)` case it is
one-dimensional. -/

/-- The product of three spaces of linear forms, with the bracketing used by
`binaryCubics`. -/
private def binaryKernelTripleProduct
    (A B C : Submodule ℝ (Form 1)) : Submodule ℝ (Form 3) :=
  submoduleProduct A (submoduleProduct B C)

private theorem binaryKernelTripleProduct_top_eq_top :
    binaryKernelTripleProduct (⊤ : Submodule ℝ (Form 1)) ⊤ ⊤ =
      (⊤ : Submodule ℝ (Form 3)) := by
  unfold binaryKernelTripleProduct
  rw [submoduleProduct_top_linears_eq_top,
    submoduleProduct_top_linear_quadratic_eq_top]

private theorem binaryKernelTripleProduct_le_linearProduct_first
    (lambda : ApolarFunctional) (B C : Submodule ℝ (Form 1)) :
    binaryKernelTripleProduct (leftApolarKernel lambda 1 5) B C ≤
      linearApolarProductSpace lambda := by
  unfold binaryKernelTripleProduct linearApolarProductSpace
  exact submoduleProduct_mono le_rfl le_top

private theorem binaryKernelTripleProduct_le_linearProduct_middle
    (lambda : ApolarFunctional) (A C : Submodule ℝ (Form 1)) :
    binaryKernelTripleProduct A (leftApolarKernel lambda 1 5) C ≤
      linearApolarProductSpace lambda := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct (leftApolarKernel lambda 1 5) C ≤
      (linearApolarProductSpace lambda).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have htarget : formMul (yz.1 : Form 1)
        (formMul (xq.1 : Form 1) (yz.2 : Form 1)) ∈
        linearApolarProductSpace lambda := by
      unfold linearApolarProductSpace
      exact formMul_mem_submoduleProduct yz.1.2 Submodule.mem_top
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        linearApolarProductSpace lambda
    have heq : formMul (xq.1 : Form 1)
        (formMul (yz.1 : Form 1) (yz.2 : Form 1)) =
        formMul (yz.1 : Form 1)
          (formMul (xq.1 : Form 1) (yz.2 : Form 1)) := by
      apply Subtype.ext
      simp [formMul]
      ring
    rw [heq]
    exact htarget
  exact hqle xq.2.2

private theorem binaryKernelTripleProduct_le_linearProduct_last
    (lambda : ApolarFunctional) (A B : Submodule ℝ (Form 1)) :
    binaryKernelTripleProduct A B (leftApolarKernel lambda 1 5) ≤
      linearApolarProductSpace lambda := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xq, rfl⟩
  have hqle : submoduleProduct B (leftApolarKernel lambda 1 5) ≤
      (linearApolarProductSpace lambda).comap
        (formMulLeft (b := 2) (xq.1 : Form 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨yz, rfl⟩
    have htarget : formMul (yz.2 : Form 1)
        (formMul (xq.1 : Form 1) (yz.1 : Form 1)) ∈
        linearApolarProductSpace lambda := by
      unfold linearApolarProductSpace
      exact formMul_mem_submoduleProduct yz.2.2 Submodule.mem_top
    change formMul (xq.1 : Form 1)
      (formMul (yz.1 : Form 1) (yz.2 : Form 1)) ∈
        linearApolarProductSpace lambda
    have heq : formMul (xq.1 : Form 1)
        (formMul (yz.1 : Form 1) (yz.2 : Form 1)) =
        formMul (yz.2 : Form 1)
          (formMul (xq.1 : Form 1) (yz.1 : Form 1)) := by
      apply Subtype.ext
      simp [formMul]
      ring
    rw [heq]
    exact htarget
  exact hqle xq.2.2

private theorem split_binaryKernelTripleProduct_le
    (E W : Submodule ℝ (Form 1)) (U : Submodule ℝ (Form 3))
    (hEEE : binaryKernelTripleProduct E E E ≤ U)
    (hEEW : binaryKernelTripleProduct E E W ≤ U)
    (hEWE : binaryKernelTripleProduct E W E ≤ U)
    (hEWW : binaryKernelTripleProduct E W W ≤ U)
    (hWEE : binaryKernelTripleProduct W E E ≤ U)
    (hWEW : binaryKernelTripleProduct W E W ≤ U)
    (hWWE : binaryKernelTripleProduct W W E ≤ U)
    (hWWW : binaryKernelTripleProduct W W W ≤ U) :
    binaryKernelTripleProduct (E ⊔ W) (E ⊔ W) (E ⊔ W) ≤ U := by
  simp only [binaryKernelTripleProduct, submoduleProduct_sup_left,
    submoduleProduct_sup_right]
  exact sup_le
    (sup_le
      (sup_le hEEE hWEE)
      (sup_le hEWE hWWE))
    (sup_le
      (sup_le hEEW hWEW)
      (sup_le hEWW hWWW))

/-- Cubics with a degree-one apolar factor, together with cubics in the
chosen essential variables, span all ternary cubics. -/
theorem linearApolarProductSpace_sup_essentialCubics_eq_top
    (lambda : ApolarFunctional) :
    linearApolarProductSpace lambda ⊔ essentialCubics lambda = ⊤ := by
  let E := leftApolarKernel lambda 1 5
  let W := essentialLinearSpace lambda
  let L := linearApolarProductSpace lambda
  let G := essentialCubics lambda
  let U := L ⊔ G
  have hEW : E ⊔ W = ⊤ := apolarKernel_sup_essentialLinearSpace lambda
  have hfirst (B C : Submodule ℝ (Form 1)) :
      binaryKernelTripleProduct E B C ≤ U :=
    (binaryKernelTripleProduct_le_linearProduct_first lambda B C).trans
      le_sup_left
  have hmiddle (A C : Submodule ℝ (Form 1)) :
      binaryKernelTripleProduct A E C ≤ U :=
    (binaryKernelTripleProduct_le_linearProduct_middle lambda A C).trans
      le_sup_left
  have hlast (A B : Submodule ℝ (Form 1)) :
      binaryKernelTripleProduct A B E ≤ U :=
    (binaryKernelTripleProduct_le_linearProduct_last lambda A B).trans
      le_sup_left
  have hWWW : binaryKernelTripleProduct W W W ≤ U := by
    change essentialCubics lambda ≤ U
    exact le_sup_right
  have htopLe : (⊤ : Submodule ℝ (Form 3)) ≤ U := by
    rw [← binaryKernelTripleProduct_top_eq_top, ← hEW]
    exact split_binaryKernelTripleProduct_le E W U
      (hfirst E E) (hfirst E W)
      (hlast E W) (hfirst W W)
      (hmiddle W E) (hmiddle W W)
      (hlast W W) hWWW
  exact top_unique htopLe

/-- Exact complete-intersection splitting of the cubic apolar kernel into
the part generated by the degree-one apolar kernel and the residual binary
cubic kernel. -/
theorem degreeThreeApolarKernel_eq_linearProduct_sup_binaryKernel
    (lambda : ApolarFunctional) :
    leftApolarKernel lambda 3 3 =
      linearApolarProductSpace lambda ⊔
        binaryCubicApolarKernel lambda := by
  apply le_antisymm
  · intro f hf
    have htop : f ∈ linearApolarProductSpace lambda ⊔
        essentialCubics lambda := by
      rw [linearApolarProductSpace_sup_essentialCubics_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨l, hl, g, hg, hsum⟩
    have hlK : l ∈ leftApolarKernel lambda 3 3 :=
      linearApolarProductSpace_le_degreeThreeKernel lambda hl
    have hgK : g ∈ leftApolarKernel lambda 3 3 := by
      have hsub := (leftApolarKernel lambda 3 3).sub_mem hf hlK
      rw [← hsum] at hsub
      simpa using hsub
    rw [← hsum]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left hl)
      (Submodule.mem_sup_right ⟨hg, hgK⟩)
  · exact sup_le
      (linearApolarProductSpace_le_degreeThreeKernel lambda)
      (fun _ h ↦ h.2)

/-- Membership form of the binary cubic-kernel splitting. -/
theorem exists_linearProduct_binaryCubic_decomposition_of_mem_kernel
    (lambda : ApolarFunctional) (f : Form 3)
    (hf : f ∈ leftApolarKernel lambda 3 3) :
    ∃ l g : Form 3,
      l ∈ linearApolarProductSpace lambda ∧
      g ∈ binaryCubicApolarKernel lambda ∧
      f = l + g := by
  rw [degreeThreeApolarKernel_eq_linearProduct_sup_binaryKernel lambda] at hf
  rcases Submodule.mem_sup.mp hf with ⟨l, hl, g, hg, hsum⟩
  exact ⟨l, g, hl, hg, hsum.symm⟩

private theorem exists_nonzero_span_of_finrank_eq_one_binaryKernel
    {d : ℕ} (Q : Submodule ℝ (Form d))
    (hQ : Module.finrank ℝ Q = 1) :
    ∃ f : Form d, f ≠ 0 ∧ Q = ℝ ∙ f := by
  have hQne : Q ≠ ⊥ := by
    intro hbot
    rw [hbot] at hQ
    simp at hQ
  obtain ⟨f, hfQ, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  refine ⟨f, hf, ?_⟩
  have hle : ℝ ∙ f ≤ Q := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl
    exact hfQ
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_singleton hf, hQ])).symm

private theorem submoduleProduct_span_singleton_eq_restrictedRange_binaryKernel
    {a b : ℕ} (f : Form a) (W : Submodule ℝ (Form b)) :
    submoduleProduct (ℝ ∙ f) W =
      LinearMap.range ((formMulLeft (b := b) f).domRestrict W) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_span_singleton.mp x.1.2 with ⟨r, hr⟩
    refine ⟨r • x.2, ?_⟩
    change formMul f ((r • x.2 : W) : Form b) =
      formMul (x.1 : Form a) (x.2 : Form b)
    rw [Submodule.coe_smul, formMul_smul_right, ← hr,
      formMul_smul_left]
  · rintro _ ⟨g, rfl⟩
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self f) g.2

/-- In the binary flat `(2,2)` Hilbert case, the binary part of the cubic
apolar kernel is exactly the essential-linear multiples of its unique
binary quadratic generator. -/
theorem binaryCubicApolarKernel_eq_quadraticKernel_product_of_flat22
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    ∃ q : Form 2, q ≠ 0 ∧
      binaryQuadraticApolarKernel lambda = ℝ ∙ q ∧
      binaryCubicApolarKernel lambda =
        submoduleProduct (ℝ ∙ q) (essentialLinearSpace lambda) := by
  let W := essentialLinearSpace lambda
  let Q₂ := binaryQuadraticApolarKernel lambda
  let Q₃ := binaryCubicApolarKernel lambda
  have hW : Module.finrank ℝ W = 2 := by
    simpa [W, h1] using finrank_essentialLinearSpace lambda
  have hQ₂dim : Module.finrank ℝ Q₂ = 1 := by
    have hdim := hilbert_two_add_finrank_binaryQuadraticApolarKernel lambda
    rw [h2,
      finrank_essentialQuadrics_eq_three_of_hilbert_one_eq_two lambda h1]
      at hdim
    simpa [Q₂] using (show Module.finrank ℝ
      (binaryQuadraticApolarKernel lambda) = 1 by omega)
  obtain ⟨q, hq, hQ₂span⟩ :=
    exists_nonzero_span_of_finrank_eq_one_binaryKernel Q₂ hQ₂dim
  have hQ₃dim : Module.finrank ℝ Q₃ = 2 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3,
      finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1] at hdim
    simpa [Q₃] using (show Module.finrank ℝ
      (binaryCubicApolarKernel lambda) = 2 by omega)
  let M := (formMulLeft (b := 1) q).domRestrict W
  have hMinj : Function.Injective M := by
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective hq hxy
  have hPdim : Module.finrank ℝ
      (submoduleProduct (ℝ ∙ q) W) = 2 := by
    rw [submoduleProduct_span_singleton_eq_restrictedRange_binaryKernel,
      LinearMap.finrank_range_of_inj hMinj, hW]
  have hle : submoduleProduct (ℝ ∙ q) W ≤ Q₃ := by
    rw [← hQ₂span]
    simpa [Q₂, Q₃, W] using
      submoduleProduct_binaryQuadraticKernel_essential_le_cubicKernel lambda
  have hEq : Q₃ = submoduleProduct (ℝ ∙ q) W := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [hPdim, hQ₃dim]
  exact ⟨q, hq, by simpa [Q₂] using hQ₂span,
    by simpa [Q₃, W] using hEq⟩

/-- In the binary flat `(3,3)` Hilbert case, the residual binary cubic
kernel has a single nonzero generator. -/
theorem binaryCubicApolarKernel_eq_span_of_flat33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ g : Form 3, g ≠ 0 ∧
      binaryCubicApolarKernel lambda = ℝ ∙ g := by
  have hQ₃dim : Module.finrank ℝ
      (binaryCubicApolarKernel lambda) = 1 := by
    have hdim := hilbert_three_add_finrank_binaryCubicApolarKernel lambda
    rw [h3,
      finrank_essentialCubics_eq_four_of_hilbert_one_eq_two lambda h1] at hdim
    omega
  exact exists_nonzero_span_of_finrank_eq_one_binaryKernel
    (binaryCubicApolarKernel lambda) hQ₃dim

/-- A concrete two-generator description of every cubic in the binary flat
`(2,2)` apolar kernel.  The first generator is the unique missing linear
variable; the second is the unique binary quadratic relation. -/
theorem exists_binaryFlat22_completeIntersection_decomposition
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 2) :
    ∃ e : Form 1, ∃ q : Form 2,
      e ≠ 0 ∧ q ≠ 0 ∧
      leftApolarKernel lambda 1 5 = ℝ ∙ e ∧
      binaryQuadraticApolarKernel lambda = ℝ ∙ q ∧
      ∀ f : Form 3, f ∈ leftApolarKernel lambda 3 3 →
        ∃ a : Form 2, ∃ b : essentialLinearSpace lambda,
          f = formMul e a + formMul q (b : Form 1) := by
  have hK₁dim : Module.finrank ℝ (leftApolarKernel lambda 1 5) = 1 :=
    finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1
  obtain ⟨e, he, hK₁⟩ :=
    exists_nonzero_span_of_finrank_eq_one_binaryKernel
      (leftApolarKernel lambda 1 5) hK₁dim
  obtain ⟨q, hq, hQ₂, hQ₃⟩ :=
    binaryCubicApolarKernel_eq_quadraticKernel_product_of_flat22
      lambda h1 h2 h3
  refine ⟨e, q, he, hq, hK₁, hQ₂, ?_⟩
  intro f hf
  obtain ⟨l, g, hl, hg, hfg⟩ :=
    exists_linearProduct_binaryCubic_decomposition_of_mem_kernel lambda f hf
  have hlRange : l ∈ LinearMap.range (formMulLeft (b := 2) e) := by
    rw [← submoduleProduct_span_singleton_top_eq_range, ← hK₁]
    exact hl
  obtain ⟨a, ha⟩ := hlRange
  have hgRange : g ∈ LinearMap.range
      ((formMulLeft (b := 1) q).domRestrict
        (essentialLinearSpace lambda)) := by
    rw [← submoduleProduct_span_singleton_eq_restrictedRange_binaryKernel,
      ← hQ₃]
    exact hg
  obtain ⟨b, hb⟩ := hgRange
  refine ⟨a, b, ?_⟩
  rw [hfg, ← ha, ← hb]
  rfl

/-- A concrete two-generator description of every cubic in the binary flat
`(3,3)` apolar kernel. -/
theorem exists_binaryFlat33_completeIntersection_decomposition
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ e : Form 1, ∃ g : Form 3,
      e ≠ 0 ∧ g ≠ 0 ∧
      leftApolarKernel lambda 1 5 = ℝ ∙ e ∧
      binaryCubicApolarKernel lambda = ℝ ∙ g ∧
      ∀ f : Form 3, f ∈ leftApolarKernel lambda 3 3 →
        ∃ a : Form 2, ∃ c : ℝ,
          f = formMul e a + c • g := by
  have hK₁dim : Module.finrank ℝ (leftApolarKernel lambda 1 5) = 1 :=
    finrank_degreeOneApolarKernel_of_hilbert_eq_two lambda h1
  obtain ⟨e, he, hK₁⟩ :=
    exists_nonzero_span_of_finrank_eq_one_binaryKernel
      (leftApolarKernel lambda 1 5) hK₁dim
  obtain ⟨g, hg, hQ₃⟩ :=
    binaryCubicApolarKernel_eq_span_of_flat33 lambda h1 h3
  refine ⟨e, g, he, hg, hK₁, hQ₃, ?_⟩
  intro f hf
  obtain ⟨l, r, hl, hr, hfr⟩ :=
    exists_linearProduct_binaryCubic_decomposition_of_mem_kernel lambda f hf
  have hlRange : l ∈ LinearMap.range (formMulLeft (b := 2) e) := by
    rw [← submoduleProduct_span_singleton_top_eq_range, ← hK₁]
    exact hl
  obtain ⟨a, ha⟩ := hlRange
  have hrSpan : r ∈ ℝ ∙ g := by
    rw [← hQ₃]
    exact hr
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrSpan
  refine ⟨a, c, ?_⟩
  rw [hfr, ← ha, ← hc]
  rfl

/-- Complete-intersection cofactors for the five factor cubics in the
binary flat `(2,2)` branch. -/
theorem exists_binaryFlat22_factorCofactors
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 2) :
    ∃ e : Form 1, ∃ q : Form 2,
      ∃ a : Fin 5 → Form 2,
      ∃ b : Fin 5 → essentialLinearSpace (residualFunctional B p u),
      e ≠ 0 ∧ q ≠ 0 ∧
      leftApolarKernel (residualFunctional B p u) 1 5 = ℝ ∙ e ∧
      binaryQuadraticApolarKernel (residualFunctional B p u) = ℝ ∙ q ∧
      ∀ i : Fin 5,
        (⟨u i, hu i⟩ : Form 3) =
          formMul e (a i) + formMul q (b i : Form 1) := by
  let lambda := residualFunctional B p u
  obtain ⟨e, q, he, hq, hK₁, hQ₂, hdecomp⟩ :=
    exists_binaryFlat22_completeIntersection_decomposition
      lambda h1 h2 h3
  have huK : ∀ i : Fin 5,
      (⟨u i, hu i⟩ : Form 3) ∈ leftApolarKernel lambda 3 3 := by
    intro i
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩)
  choose a b hab using fun i ↦ hdecomp (⟨u i, hu i⟩ : Form 3) (huK i)
  exact ⟨e, q, a, b, he, hq, hK₁, hQ₂, hab⟩

/-- Complete-intersection cofactors for the five factor cubics in the
binary flat `(3,3)` branch. -/
theorem exists_binaryFlat33_factorCofactors
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3) :
    ∃ e : Form 1, ∃ g : Form 3,
      ∃ a : Fin 5 → Form 2, ∃ c : Fin 5 → ℝ,
      e ≠ 0 ∧ g ≠ 0 ∧
      leftApolarKernel (residualFunctional B p u) 1 5 = ℝ ∙ e ∧
      binaryCubicApolarKernel (residualFunctional B p u) = ℝ ∙ g ∧
      ∀ i : Fin 5,
        (⟨u i, hu i⟩ : Form 3) = formMul e (a i) + c i • g := by
  let lambda := residualFunctional B p u
  obtain ⟨e, g, he, hg, hK₁, hQ₃, hdecomp⟩ :=
    exists_binaryFlat33_completeIntersection_decomposition lambda h1 h3
  have huK : ∀ i : Fin 5,
      (⟨u i, hu i⟩ : Form 3) ∈ leftApolarKernel lambda 3 3 := by
    intro i
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩)
  choose a c hac using fun i ↦ hdecomp (⟨u i, hu i⟩ : Form 3) (huK i)
  exact ⟨e, g, a, c, he, hg, hK₁, hQ₃, hac⟩

end TernarySextic
