import TernarySextic.TernarySexticProof.QuadraticShadowSevenPersistence
import TernarySextic.TernarySexticProof.BinaryFlat22PresentationShadowCombinatorics
import TernarySextic.TernarySexticProof.BinaryFlat22ColonGrowthBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

/-! # The genuine graph presentation in the flat `(2,2)` branch

The degree-three complete-intersection presentation is the map

`S₂ ⊕ S₁ → S₃,  (a,b) ↦ e*a + q*b`.

It has the nonmonomial relation `(-q,e)`.  If a presentation subspace
contains this relation, its first and second module shadows contain the
whole degree-four and degree-five relation blocks.  Consequently passage
from the module shadows to the ordinary shadows subtracts exactly three
and six dimensions.  This is the quotient-free graph identity needed in
the dimension-ten branch; no assertion `qW ⊆ L` is made.
-/

/-- The flat `(2,2)` presentation in coefficient degree three. -/
def flat22PresentationDegreeThreeMap (e : Form 1) (q : Form 2) :
    (Form 2 × Form 1) →ₗ[ℝ] Form 3 where
  toFun x := formMul e x.1 + formMul q x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, formMul_add_right]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      formMul_smul_right]
    module

/-- The same presentation after one multiplication by a linear form. -/
def flat22PresentationDegreeFourMap (e : Form 1) (q : Form 2) :
    (Form 3 × Form 2) →ₗ[ℝ] Form 4 where
  toFun x := formMul e x.1 + formMul q x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, formMul_add_right]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      formMul_smul_right]
    module

/-- The same presentation after two multiplications by linear forms. -/
def flat22PresentationDegreeFiveMap (e : Form 1) (q : Form 2) :
    (Form 4 × Form 3) →ₗ[ℝ] Form 5 where
  toFun x := formMul e x.1 + formMul q x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, formMul_add_right]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      formMul_smul_right]
    module

/-- Coordinatewise multiplication of a degree-three presentation vector
by a linear form. -/
def flat22PresentationMulLinear
    (x : Form 2 × Form 1) (ell : Form 1) : Form 3 × Form 2 :=
  (formMul x.1 ell, formMul x.2 ell)

/-- Coordinatewise multiplication of a degree-three presentation vector
by a quadratic form. -/
def flat22PresentationMulQuadratic
    (x : Form 2 × Form 1) (s : Form 2) : Form 4 × Form 3 :=
  (formMul x.1 s, formMul x.2 s)

/-- The first module shadow of a presentation subspace. -/
def flat22PresentationLinearShadow
    (P : Submodule ℝ (Form 2 × Form 1)) :
    Submodule ℝ (Form 3 × Form 2) :=
  Submodule.span ℝ (Set.range fun x : P × (⊤ : Submodule ℝ (Form 1)) ↦
    flat22PresentationMulLinear x.1 x.2)

/-- The second module shadow of a presentation subspace. -/
def flat22PresentationQuadraticShadow
    (P : Submodule ℝ (Form 2 × Form 1)) :
    Submodule ℝ (Form 4 × Form 3) :=
  Submodule.span ℝ (Set.range fun x : P × (⊤ : Submodule ℝ (Form 2)) ↦
    flat22PresentationMulQuadratic x.1 x.2)

theorem flat22PresentationDegreeFourMap_mulLinear
    (e : Form 1) (q : Form 2) (x : Form 2 × Form 1) (ell : Form 1) :
    flat22PresentationDegreeFourMap e q
        (flat22PresentationMulLinear x ell) =
      formMul (flat22PresentationDegreeThreeMap e q x) ell := by
  change formMul e (formMul x.1 ell) + formMul q (formMul x.2 ell) =
    formMul (formMul e x.1 + formMul q x.2) ell
  apply Subtype.ext
  simp only [formMul, Submodule.coe_add]
  ring

theorem flat22PresentationDegreeFiveMap_mulQuadratic
    (e : Form 1) (q : Form 2) (x : Form 2 × Form 1) (s : Form 2) :
    flat22PresentationDegreeFiveMap e q
        (flat22PresentationMulQuadratic x s) =
      formMul (flat22PresentationDegreeThreeMap e q x) s := by
  change formMul e (formMul x.1 s) + formMul q (formMul x.2 s) =
    formMul (formMul e x.1 + formMul q x.2) s
  apply Subtype.ext
  simp only [formMul, Submodule.coe_add]
  ring

/-- Mapping the first presentation shadow is exactly the ordinary linear
shadow of the mapped cubic space. -/
theorem map_flat22PresentationLinearShadow
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2) :
    (flat22PresentationLinearShadow P).map
        (flat22PresentationDegreeFourMap e q) =
      submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
        (⊤ : Submodule ℝ (Form 1)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction
      (p := fun (x : Form 3 × Form 2) _hx ↦
        flat22PresentationDegreeFourMap e q x ∈
          submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
            (⊤ : Submodule ℝ (Form 1)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z, rfl⟩
      rw [flat22PresentationDegreeFourMap_mulLinear]
      have hz : flat22PresentationDegreeThreeMap e q z.1 ∈
          P.map (flat22PresentationDegreeThreeMap e q) :=
        ⟨(z.1 : Form 2 × Form 1), z.1.2, rfl⟩
      exact formMul_mem_submoduleProduct hz z.2.2
    · simp
    · intro a b _ha _hb ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ha ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hxeq⟩ := z.1.2
    refine ⟨flat22PresentationMulLinear x (z.2 : Form 1), ?_, ?_⟩
    · exact Submodule.subset_span ⟨
        (⟨x, hx⟩, ⟨(z.2 : Form 1), z.2.2⟩), rfl⟩
    · rw [flat22PresentationDegreeFourMap_mulLinear, hxeq]

/-- Mapping the second presentation shadow is exactly the ordinary
quadratic shadow of the mapped cubic space. -/
theorem map_flat22PresentationQuadraticShadow
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2) :
    (flat22PresentationQuadraticShadow P).map
        (flat22PresentationDegreeFiveMap e q) =
      submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
        (⊤ : Submodule ℝ (Form 2)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction
      (p := fun (x : Form 4 × Form 3) _hx ↦
        flat22PresentationDegreeFiveMap e q x ∈
          submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
            (⊤ : Submodule ℝ (Form 2)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z, rfl⟩
      rw [flat22PresentationDegreeFiveMap_mulQuadratic]
      have hz : flat22PresentationDegreeThreeMap e q z.1 ∈
          P.map (flat22PresentationDegreeThreeMap e q) :=
        ⟨(z.1 : Form 2 × Form 1), z.1.2, rfl⟩
      exact formMul_mem_submoduleProduct hz z.2.2
    · simp
    · intro a b _ha _hb ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ha ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hxeq⟩ := z.1.2
    refine ⟨flat22PresentationMulQuadratic x (z.2 : Form 2), ?_, ?_⟩
    · exact Submodule.subset_span ⟨
        (⟨x, hx⟩, ⟨(z.2 : Form 2), z.2.2⟩), rfl⟩
    · rw [flat22PresentationDegreeFiveMap_mulQuadratic, hxeq]

/-- The distinguished nonmonomial complete-intersection relation. -/
def flat22PresentationRelation (e : Form 1) (q : Form 2) :
    Form 2 × Form 1 := (-q, e)

theorem flat22PresentationRelation_mem_kernel
    (e : Form 1) (q : Form 2) :
    flat22PresentationRelation e q ∈
      LinearMap.ker (flat22PresentationDegreeThreeMap e q) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  change e.1 * (-q.1) + q.1 * e.1 = 0
  ring

/-- The honest presentation space is the full inverse image of the chosen
cubic subspace, not a split sum of its two cofactor projections. -/
def flat22PresentationPreimage
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    Submodule ℝ (Form 2 × Form 1) :=
  L.comap (flat22PresentationDegreeThreeMap e q)

theorem flat22PresentationRelation_mem_preimage
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2) :
    flat22PresentationRelation e q ∈
      flat22PresentationPreimage L e q := by
  change flat22PresentationDegreeThreeMap e q
    (flat22PresentationRelation e q) ∈ L
  rw [LinearMap.mem_ker.mp (flat22PresentationRelation_mem_kernel e q)]
  exact L.zero_mem

/-- If `L` lies in the complete-intersection image, applying the
presentation map to its full preimage recovers exactly `L`. -/
theorem map_flat22PresentationPreimage_eq
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    (flat22PresentationPreimage L e q).map
        (flat22PresentationDegreeThreeMap e q) = L := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro f hf
    obtain ⟨x, hx⟩ := hrange hf
    refine ⟨x, ?_, hx⟩
    change flat22PresentationDegreeThreeMap e q x ∈ L
    rw [hx]
    exact hf

/-- A displayed cofactor family places its cubic span in the image of the
genuine presentation map. -/
theorem span_cofactorFamily_le_flat22PresentationRange
    {n : ℕ} (u : Fin n → Form 3) (e : Form 1) (q : Form 2)
    (a : Fin n → Form 2) (b : Fin n → Form 1)
    (hdecomp : ∀ i, u i = formMul e (a i) + formMul q (b i)) :
    Submodule.span ℝ (Set.range u) ≤
      LinearMap.range (flat22PresentationDegreeThreeMap e q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨(a i, b i), ?_⟩
  simpa [flat22PresentationDegreeThreeMap] using (hdecomp i).symm

/-- Equal-degree homogeneous divisibility by a nonzero form is scalar
divisibility after dehomogenizing. -/
private theorem mem_span_singleton_of_homogenize_dvd_graph
    {d : ℕ} {f g : Form d} (hf : f ≠ 0)
    (hdiv : homogenizeForm f ∣ homogenizeForm g) :
    g ∈ ℝ ∙ f := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨a, ha⟩ := hdiv
  have hFne : homogenizeForm f ≠ 0 := by
    intro hzero
    apply hf
    apply homogenizeForm_injective d
    simpa using hzero
  have hGne : homogenizeForm g ≠ 0 := by
    intro hzero
    apply hg
    apply homogenizeForm_injective d
    simpa using hzero
  have hane : a ≠ 0 := by
    intro hazero
    apply hGne
    rw [ha, hazero, mul_zero]
  have hFdegree : (homogenizeForm f).totalDegree = d :=
    (homogenizeForm_isHomogeneous f).totalDegree hFne
  have hGdegree : (homogenizeForm g).totalDegree = d :=
    (homogenizeForm_isHomogeneous g).totalDegree hGne
  have hmulDegree := MvPolynomial.totalDegree_mul_of_isDomain hFne hane
  rw [← ha, hFdegree, hGdegree] at hmulDegree
  have hadegree : a.totalDegree = 0 := by omega
  have haC : a = MvPolynomial.C (a.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hadegree
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a.coeff 0, ?_⟩
  apply Subtype.ext
  have hdehom := congrArg dehomogenizeHomPoly ha
  have hC : dehomogenizeHomPoly (MvPolynomial.C (a.coeff 0)) =
      MvPolynomial.C (a.coeff 0) := by
    simp [dehomogenizeHomPoly]
  rw [map_mul, dehomogenize_homogenizeForm, haC, hC,
    dehomogenize_homogenizeForm] at hdehom
  simpa [MvPolynomial.smul_eq_C_mul, mul_comm] using hdehom.symm

/-- Coprimality makes the degree-three presentation kernel precisely the
line spanned by `(-q,e)`. -/
theorem ker_flat22PresentationDegreeThreeMap_eq_relationLine
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    LinearMap.ker (flat22PresentationDegreeThreeMap e q) =
      ℝ ∙ flat22PresentationRelation e q := by
  apply le_antisymm
  · intro x hx
    have hzero := LinearMap.mem_ker.mp hx
    change formMul e x.1 + formMul q x.2 = 0 at hzero
    have hhom := congrArg homogenizeForm hzero
    rw [homogenizeForm_add, homogenizeForm_formMul,
      homogenizeForm_formMul, homogenizeForm_zero] at hhom
    have hdvd : homogenizeForm e ∣
        homogenizeForm q * homogenizeForm x.2 := by
      refine ⟨-homogenizeForm x.1, ?_⟩
      rw [mul_neg]
      linear_combination hhom
    have heDvdB : homogenizeForm e ∣ homogenizeForm x.2 :=
      heq.dvd_of_dvd_mul_left hdvd
    have hbmem : x.2 ∈ ℝ ∙ e :=
      mem_span_singleton_of_homogenize_dvd_graph he heDvdB
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbmem
    have ha : x.1 = c • (-q) := by
      apply Subtype.ext
      have heval : e.1 ≠ 0 := by
        intro hz
        exact he (Subtype.ext hz)
      apply mul_left_cancel₀ heval
      have hz := congrArg Subtype.val hzero
      rw [← hc] at hz
      simp only [formMul, Submodule.coe_add, Submodule.coe_zero,
        Submodule.coe_smul, MvPolynomial.smul_eq_C_mul] at hz
      change e.1 * x.1.1 = e.1 * (c • (-q)).1
      simp only [Submodule.coe_smul, Submodule.coe_neg,
        MvPolynomial.smul_eq_C_mul]
      linear_combination hz
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    apply Prod.ext
    · simpa [flat22PresentationRelation] using ha.symm
    · simpa [flat22PresentationRelation] using hc
  · rw [Submodule.span_singleton_le_iff_mem]
    exact flat22PresentationRelation_mem_kernel e q

theorem finrank_ker_flat22PresentationDegreeThreeMap
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeThreeMap e q)) = 1 := by
  rw [ker_flat22PresentationDegreeThreeMap_eq_relationLine e q he heq]
  apply finrank_span_singleton
  intro hzero
  have hsecond := congrArg Prod.snd hzero
  exact he (by simpa [flat22PresentationRelation] using hsecond)

/-- Degree-four multiples of the presentation relation. -/
def flat22PresentationLinearRelationMap (e : Form 1) (q : Form 2) :
    Form 1 →ₗ[ℝ] (Form 3 × Form 2) where
  toFun ell := flat22PresentationMulLinear
    (flat22PresentationRelation e q) ell
  map_add' x y := by
    ext <;> simp [flat22PresentationMulLinear, formMul_add_right]
  map_smul' c x := by
    ext <;> simp [flat22PresentationMulLinear, formMul_smul_right]

/-- Degree-five multiples of the presentation relation. -/
def flat22PresentationQuadraticRelationMap (e : Form 1) (q : Form 2) :
    Form 2 →ₗ[ℝ] (Form 4 × Form 3) where
  toFun s := flat22PresentationMulQuadratic
    (flat22PresentationRelation e q) s
  map_add' x y := by
    ext <;> simp [flat22PresentationMulQuadratic, formMul_add_right]
  map_smul' c x := by
    ext <;> simp [flat22PresentationMulQuadratic, formMul_smul_right]

theorem flat22PresentationLinearRelationMap_injective
    {e : Form 1} (he : e ≠ 0) (q : Form 2) :
    Function.Injective (flat22PresentationLinearRelationMap e q) := by
  intro x y hxy
  have hsecond := congrArg Prod.snd hxy
  exact formMulLeft_injective he hsecond

theorem flat22PresentationQuadraticRelationMap_injective
    {e : Form 1} (he : e ≠ 0) (q : Form 2) :
    Function.Injective (flat22PresentationQuadraticRelationMap e q) := by
  intro x y hxy
  have hsecond := congrArg Prod.snd hxy
  exact formMulLeft_injective he hsecond

/-- Coprimality makes the degree-four kernel exactly the linear multiples
of the nonmonomial CI relation. -/
theorem ker_flat22PresentationDegreeFourMap_eq_relationRange
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    LinearMap.ker (flat22PresentationDegreeFourMap e q) =
      LinearMap.range (flat22PresentationLinearRelationMap e q) := by
  apply le_antisymm
  · intro x hx
    have hzero := LinearMap.mem_ker.mp hx
    change formMul e x.1 + formMul q x.2 = 0 at hzero
    have hhom := congrArg homogenizeForm hzero
    rw [homogenizeForm_add, homogenizeForm_formMul,
      homogenizeForm_formMul, homogenizeForm_zero] at hhom
    have hdvd : homogenizeForm e ∣
        homogenizeForm q * homogenizeForm x.2 := by
      refine ⟨-homogenizeForm x.1, ?_⟩
      rw [mul_neg]
      linear_combination hhom
    have heDvdB : homogenizeForm e ∣ homogenizeForm x.2 :=
      heq.dvd_of_dvd_mul_left hdvd
    obtain ⟨ell, hell⟩ :=
      exists_linearFactor_of_homogenize_dvd e he x.2 heDvdB
    have ha : x.1 = -formMul q ell := by
      apply Subtype.ext
      have heval : e.1 ≠ 0 := by
        intro hz
        exact he (Subtype.ext hz)
      apply mul_left_cancel₀ heval
      have hz := congrArg Subtype.val hzero
      rw [hell] at hz
      simp only [formMul, Submodule.coe_add, Submodule.coe_zero] at hz
      change e.1 * x.1.1 = e.1 * (-(q.1 * ell.1))
      linear_combination hz
    refine ⟨ell, ?_⟩
    apply Prod.ext
    · change formMul (-q) ell = x.1
      calc
        formMul (-q) ell = -formMul q ell := by
          apply Subtype.ext
          simp [formMul]
        _ = x.1 := ha.symm
    · change formMul e ell = x.2
      exact hell.symm
  · rintro _ ⟨ell, rfl⟩
    rw [LinearMap.mem_ker]
    change flat22PresentationDegreeFourMap e q
      (flat22PresentationMulLinear
        (flat22PresentationRelation e q) ell) = 0
    rw [flat22PresentationDegreeFourMap_mulLinear]
    have hzero := LinearMap.mem_ker.mp
      (flat22PresentationRelation_mem_kernel e q)
    rw [hzero, formMul_zero_left]

theorem finrank_ker_flat22PresentationDegreeFourMap
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFourMap e q)) = 3 := by
  rw [ker_flat22PresentationDegreeFourMap_eq_relationRange e q he heq,
    LinearMap.finrank_range_of_inj
      (flat22PresentationLinearRelationMap_injective he q),
    finrank_form_one]

/-- Coprimality likewise makes the degree-five kernel exactly the
quadratic multiples of the nonmonomial CI relation. -/
theorem ker_flat22PresentationDegreeFiveMap_eq_relationRange
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    LinearMap.ker (flat22PresentationDegreeFiveMap e q) =
      LinearMap.range (flat22PresentationQuadraticRelationMap e q) := by
  apply le_antisymm
  · intro x hx
    have hzero := LinearMap.mem_ker.mp hx
    change formMul e x.1 + formMul q x.2 = 0 at hzero
    have hhom := congrArg homogenizeForm hzero
    rw [homogenizeForm_add, homogenizeForm_formMul,
      homogenizeForm_formMul, homogenizeForm_zero] at hhom
    have hdvd : homogenizeForm e ∣
        homogenizeForm q * homogenizeForm x.2 := by
      refine ⟨-homogenizeForm x.1, ?_⟩
      rw [mul_neg]
      linear_combination hhom
    have heDvdB : homogenizeForm e ∣ homogenizeForm x.2 :=
      heq.dvd_of_dvd_mul_left hdvd
    obtain ⟨s, hs⟩ :=
      exists_quadraticFactor_of_homogenize_dvd e he x.2 heDvdB
    have ha : x.1 = -formMul q s := by
      apply Subtype.ext
      have heval : e.1 ≠ 0 := by
        intro hz
        exact he (Subtype.ext hz)
      apply mul_left_cancel₀ heval
      have hz := congrArg Subtype.val hzero
      rw [hs] at hz
      simp only [formMul, Submodule.coe_add, Submodule.coe_zero] at hz
      change e.1 * x.1.1 = e.1 * (-(q.1 * s.1))
      linear_combination hz
    refine ⟨s, ?_⟩
    apply Prod.ext
    · change formMul (-q) s = x.1
      calc
        formMul (-q) s = -formMul q s := by
          apply Subtype.ext
          simp [formMul]
        _ = x.1 := ha.symm
    · change formMul e s = x.2
      exact hs.symm
  · rintro _ ⟨s, rfl⟩
    rw [LinearMap.mem_ker]
    change flat22PresentationDegreeFiveMap e q
      (flat22PresentationMulQuadratic
        (flat22PresentationRelation e q) s) = 0
    rw [flat22PresentationDegreeFiveMap_mulQuadratic]
    have hzero := LinearMap.mem_ker.mp
      (flat22PresentationRelation_mem_kernel e q)
    rw [hzero, formMul_zero_left]

theorem finrank_ker_flat22PresentationDegreeFiveMap
    (e : Form 1) (q : Form 2) (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q)) :
    Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFiveMap e q)) = 6 := by
  rw [ker_flat22PresentationDegreeFiveMap_eq_relationRange e q he heq,
    LinearMap.finrank_range_of_inj
      (flat22PresentationQuadraticRelationMap_injective he q),
    finrank_form_two]

theorem range_flat22PresentationLinearRelationMap_le_shadow
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (hrel : flat22PresentationRelation e q ∈ P) :
    LinearMap.range (flat22PresentationLinearRelationMap e q) ≤
      flat22PresentationLinearShadow P := by
  rintro _ ⟨ell, rfl⟩
  exact Submodule.subset_span ⟨
    (⟨flat22PresentationRelation e q, hrel⟩,
      ⟨ell, Submodule.mem_top⟩), rfl⟩

theorem range_flat22PresentationQuadraticRelationMap_le_shadow
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (hrel : flat22PresentationRelation e q ∈ P) :
    LinearMap.range (flat22PresentationQuadraticRelationMap e q) ≤
      flat22PresentationQuadraticShadow P := by
  rintro _ ⟨s, rfl⟩
  exact Submodule.subset_span ⟨
    (⟨flat22PresentationRelation e q, hrel⟩,
      ⟨s, Submodule.mem_top⟩), rfl⟩

private theorem finrank_map_add_finrank_inf_ker_graph
    {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y]
    (A : Submodule ℝ V) [FiniteDimensional ℝ A]
    (φ : V →ₗ[ℝ] Y) :
    Module.finrank ℝ (A.map φ) +
        Module.finrank ℝ ↑(A ⊓ LinearMap.ker φ) =
      Module.finrank ℝ A := by
  have h := (φ.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hcomap : (LinearMap.ker φ).comap A.subtype =
      (A ⊓ LinearMap.ker φ).comap A.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

/-- The degree-three preimage has one more dimension than its cubic image:
the extra direction is exactly the complete-intersection relation. -/
theorem finrank_flat22PresentationSpace_eq_image_add_one
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hker : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeThreeMap e q)) = 1) :
    Module.finrank ℝ P =
      Module.finrank ℝ (P.map (flat22PresentationDegreeThreeMap e q)) + 1 := by
  let R : Submodule ℝ (Form 2 × Form 1) :=
    ℝ ∙ flat22PresentationRelation e q
  let F := flat22PresentationDegreeThreeMap e q
  have hrelNe : flat22PresentationRelation e q ≠ 0 := by
    intro hzero
    have hsecond := congrArg Prod.snd hzero
    exact he (by simpa [flat22PresentationRelation] using hsecond)
  have hRker : R ≤ LinearMap.ker F := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact flat22PresentationRelation_mem_kernel e q
  have hRdim : Module.finrank ℝ R = 1 := by
    exact finrank_span_singleton hrelNe
  have hReq : R = LinearMap.ker F := by
    apply Submodule.eq_of_le_of_finrank_eq hRker
    rw [hRdim]
    exact hker.symm
  have hkerLe : LinearMap.ker F ≤ P := by
    rw [← hReq, Submodule.span_singleton_le_iff_mem]
    exact hrel
  have hinf : P ⊓ LinearMap.ker F = LinearMap.ker F :=
    inf_eq_right.mpr hkerLe
  have hrank := finrank_map_add_finrank_inf_ker_graph P F
  dsimp only [F] at hrank hinf
  rw [hinf, hker] at hrank
  exact hrank.symm

/-- In the rank-five application the honest presentation preimage is a
six-plane, rather than the five-plane obtained after applying the CI map. -/
theorem finrank_flat22PresentationSpace_eq_six
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hker : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeThreeMap e q)) = 1)
    (himage : Module.finrank ℝ
      (P.map (flat22PresentationDegreeThreeMap e q)) = 5) :
    Module.finrank ℝ P = 6 := by
  rw [finrank_flat22PresentationSpace_eq_image_add_one
    P e q he hrel hker, himage]

/-- The full inverse image of a five-plane in the CI image is the honest
six-dimensional presentation space. -/
theorem finrank_flat22PresentationPreimage_eq_six
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hker : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeThreeMap e q)) = 1)
    (hL : Module.finrank ℝ L = 5)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ (flat22PresentationPreimage L e q) = 6 := by
  apply finrank_flat22PresentationSpace_eq_six
    (flat22PresentationPreimage L e q) e q he
    (flat22PresentationRelation_mem_preimage L e q) hker
  rw [map_flat22PresentationPreimage_eq L e q hrange]
  exact hL

theorem finrank_flat22PresentationPreimage_eq_six_of_coprime
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hL : Module.finrank ℝ L = 5)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ (flat22PresentationPreimage L e q) = 6 :=
  finrank_flat22PresentationPreimage_eq_six L e q he
    (finrank_ker_flat22PresentationDegreeThreeMap e q he heq)
    hL hrange

/-- Exact first-shadow correction for the genuine graph presentation. -/
theorem finrank_flat22PresentationLinearShadow_eq_add_three
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hker : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFourMap e q)) = 3) :
    Module.finrank ℝ (flat22PresentationLinearShadow P) =
      Module.finrank ℝ
          (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
            (⊤ : Submodule ℝ (Form 1))) + 3 := by
  let R := LinearMap.range (flat22PresentationLinearRelationMap e q)
  let S := flat22PresentationLinearShadow P
  let F := flat22PresentationDegreeFourMap e q
  have hRker : R ≤ LinearMap.ker F := by
    rintro _ ⟨ell, rfl⟩
    rw [LinearMap.mem_ker]
    change flat22PresentationDegreeFourMap e q
      (flat22PresentationMulLinear
        (flat22PresentationRelation e q) ell) = 0
    rw [flat22PresentationDegreeFourMap_mulLinear]
    have hzero := LinearMap.mem_ker.mp
      (flat22PresentationRelation_mem_kernel e q)
    rw [hzero, formMul_zero_left]
  have hRdim : Module.finrank ℝ R = 3 := by
    rw [show R = LinearMap.range
      (flat22PresentationLinearRelationMap e q) by rfl,
      LinearMap.finrank_range_of_inj
        (flat22PresentationLinearRelationMap_injective he q),
      finrank_form_one]
  have hReq : R = LinearMap.ker F := by
    apply Submodule.eq_of_le_of_finrank_eq hRker
    rw [hRdim]
    exact hker.symm
  have hkerLe : LinearMap.ker F ≤ S := by
    rw [← hReq]
    exact range_flat22PresentationLinearRelationMap_le_shadow
      P e q hrel
  have hinf : S ⊓ LinearMap.ker F = LinearMap.ker F :=
    inf_eq_right.mpr hkerLe
  have hrank := finrank_map_add_finrank_inf_ker_graph S F
  dsimp only [S, F] at hrank hinf
  rw [hinf, hker, map_flat22PresentationLinearShadow] at hrank
  exact hrank.symm

/-- Exact second-shadow correction for the genuine graph presentation. -/
theorem finrank_flat22PresentationQuadraticShadow_eq_add_six
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hker : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFiveMap e q)) = 6) :
    Module.finrank ℝ (flat22PresentationQuadraticShadow P) =
      Module.finrank ℝ
          (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
            (⊤ : Submodule ℝ (Form 2))) + 6 := by
  let R := LinearMap.range (flat22PresentationQuadraticRelationMap e q)
  let S := flat22PresentationQuadraticShadow P
  let F := flat22PresentationDegreeFiveMap e q
  have hRker : R ≤ LinearMap.ker F := by
    rintro _ ⟨s, rfl⟩
    rw [LinearMap.mem_ker]
    change flat22PresentationDegreeFiveMap e q
      (flat22PresentationMulQuadratic
        (flat22PresentationRelation e q) s) = 0
    rw [flat22PresentationDegreeFiveMap_mulQuadratic]
    have hzero := LinearMap.mem_ker.mp
      (flat22PresentationRelation_mem_kernel e q)
    rw [hzero, formMul_zero_left]
  have hRdim : Module.finrank ℝ R = 6 := by
    rw [show R = LinearMap.range
      (flat22PresentationQuadraticRelationMap e q) by rfl,
      LinearMap.finrank_range_of_inj
        (flat22PresentationQuadraticRelationMap_injective he q),
      finrank_form_two]
  have hReq : R = LinearMap.ker F := by
    apply Submodule.eq_of_le_of_finrank_eq hRker
    rw [hRdim]
    exact hker.symm
  have hkerLe : LinearMap.ker F ≤ S := by
    rw [← hReq]
    exact range_flat22PresentationQuadraticRelationMap_le_shadow
      P e q hrel
  have hinf : S ⊓ LinearMap.ker F = LinearMap.ker F :=
    inf_eq_right.mpr hkerLe
  have hrank := finrank_map_add_finrank_inf_ker_graph S F
  dsimp only [S, F] at hrank hinf
  rw [hinf, hker, map_flat22PresentationQuadraticShadow] at hrank
  exact hrank.symm

/-- With the exact relation correction, ordinary shadow dimension ten is
equivalent to presentation-module shadow dimension thirteen. -/
theorem flat22_graph_shadowTen_iff_presentationShadowThirteen
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hkerFour : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFourMap e q)) = 3) :
    Module.finrank ℝ
        (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
          (⊤ : Submodule ℝ (Form 1))) = 10 ↔
      Module.finrank ℝ (flat22PresentationLinearShadow P) = 13 := by
  rw [finrank_flat22PresentationLinearShadow_eq_add_three
    P e q he hrel hkerFour]
  omega

/-- The desired ordinary quadratic-shadow bound is exactly the
twenty-two-dimensional second-shadow bound in the presentation module. -/
theorem flat22_graph_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hkerFive : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFiveMap e q)) = 6) :
    Module.finrank ℝ
        (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
          (⊤ : Submodule ℝ (Form 2))) ≤ 16 ↔
      Module.finrank ℝ (flat22PresentationQuadraticShadow P) ≤ 22 := by
  rw [finrank_flat22PresentationQuadraticShadow_eq_add_six
    P e q he hrel hkerFive]
  omega

/-- The first-shadow equivalence specialized to the actual full preimage
of `L`. -/
theorem flat22_preimage_shadowTen_iff_presentationShadowThirteen
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hkerFour : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFourMap e q)) = 3)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10 ↔
      Module.finrank ℝ
        (flat22PresentationLinearShadow
          (flat22PresentationPreimage L e q)) = 13 := by
  have h := flat22_graph_shadowTen_iff_presentationShadowThirteen
    (flat22PresentationPreimage L e q) e q he
    (flat22PresentationRelation_mem_preimage L e q) hkerFour
  rw [map_flat22PresentationPreimage_eq L e q hrange] at h
  exact h

/-- The second-shadow equivalence specialized to the actual full preimage
of `L`. -/
theorem flat22_preimage_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hkerFive : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFiveMap e q)) = 6)
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16 ↔
      Module.finrank ℝ
        (flat22PresentationQuadraticShadow
          (flat22PresentationPreimage L e q)) ≤ 22 := by
  have h :=
    flat22_graph_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo
      (flat22PresentationPreimage L e q) e q he
      (flat22PresentationRelation_mem_preimage L e q) hkerFive
  rw [map_flat22PresentationPreimage_eq L e q hrange] at h
  exact h

/-- Coprime form of the actual-preimage first-shadow equivalence. -/
theorem flat22_preimage_shadowTen_iff_presentationShadowThirteen_of_coprime
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) = 10 ↔
      Module.finrank ℝ
        (flat22PresentationLinearShadow
          (flat22PresentationPreimage L e q)) = 13 :=
  flat22_preimage_shadowTen_iff_presentationShadowThirteen
    L e q he (finrank_ker_flat22PresentationDegreeFourMap e q he heq)
      hrange

/-- Coprime form of the actual-preimage second-shadow equivalence. -/
theorem flat22_preimage_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo_of_coprime
    (L : Submodule ℝ (Form 3)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (heq : IsRelPrime (homogenizeForm e) (homogenizeForm q))
    (hrange : L ≤ LinearMap.range
      (flat22PresentationDegreeThreeMap e q)) :
    Module.finrank ℝ
        (submoduleProduct L (⊤ : Submodule ℝ (Form 2))) ≤ 16 ↔
      Module.finrank ℝ
        (flat22PresentationQuadraticShadow
          (flat22PresentationPreimage L e q)) ≤ 22 :=
  flat22_preimage_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo
    L e q he (finrank_ker_flat22PresentationDegreeFiveMap e q he heq)
      hrange

/-- The exact numerical graph bridge in the dimension-ten branch.  The
remaining mathematical statement is now precisely the module persistence
bound `dim(P*S₂) ≤ 22`. -/
theorem flat22_graph_shadowTen_quadraticProduct_le_sixteen
    (P : Submodule ℝ (Form 2 × Form 1)) (e : Form 1) (q : Form 2)
    (he : e ≠ 0)
    (hrel : flat22PresentationRelation e q ∈ P)
    (hkerFour : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFourMap e q)) = 3)
    (hkerFive : Module.finrank ℝ
      (LinearMap.ker (flat22PresentationDegreeFiveMap e q)) = 6)
    (hshadowTen : Module.finrank ℝ
      (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
        (⊤ : Submodule ℝ (Form 1))) = 10)
    (hpersistence : Module.finrank ℝ
      (flat22PresentationQuadraticShadow P) ≤ 22) :
    Module.finrank ℝ (flat22PresentationLinearShadow P) = 13 ∧
      Module.finrank ℝ
        (submoduleProduct (P.map (flat22PresentationDegreeThreeMap e q))
          (⊤ : Submodule ℝ (Form 2))) ≤ 16 := by
  constructor
  · exact (flat22_graph_shadowTen_iff_presentationShadowThirteen
      P e q he hrel hkerFour).mp hshadowTen
  · exact (flat22_graph_quadraticProduct_le_sixteen_iff_presentation_le_twentyTwo
      P e q he hrel hkerFive).mpr hpersistence

end TernarySextic
