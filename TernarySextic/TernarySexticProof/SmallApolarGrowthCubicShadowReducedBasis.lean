import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowEquality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! Row-reduction infrastructure for the equality cases of the ternary
cubic shadow bound. -/

/-- Extract from a cubic the coefficients at the leading monomials of a
fixed finite family. -/
def familyLeadingCoefficientMap
    {ι : Type*} [Fintype ι] (q : ι → Form 3) :
    Form 3 →ₗ[ℝ] (ι → ℝ) where
  toFun f i := f.1.coeff (MonomialOrder.lex.degree (q i).1)
  map_add' f g := by
    funext i
    simp
  map_smul' r f := by
    funext i
    simp

@[simp] theorem familyLeadingCoefficientMap_apply
    {ι : Type*} [Fintype ι] (q : ι → Form 3)
    (f : Form 3) (i : ι) :
    familyLeadingCoefficientMap q f i =
      f.1.coeff (MonomialOrder.lex.degree (q i).1) := rfl

/-- The coefficient columns of a family with distinct nonzero leading
monomials are linearly independent.  This is the triangular-matrix step
needed to replace an echelon family by its reduced echelon family. -/
theorem linearIndependent_familyLeadingCoefficientMap
    {ι : Type*} [Fintype ι]
    (q : ι → Form 3) (hne : ∀ i, q i ≠ 0)
    (hinj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1)) :
    LinearIndependent ℝ
      (fun i ↦ familyLeadingCoefficientMap q (q i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let active : Finset ι := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hactive : active.Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact hci
  let degrees : Finset m.syn :=
    active.image (fun j ↦ m.toSyn (m.degree (q j).1))
  have hdegrees : degrees.Nonempty := hactive.image _
  let delta : m.syn := degrees.max' hdegrees
  have hdeltaMem : delta ∈ degrees :=
    Finset.max'_mem degrees hdegrees
  obtain ⟨j, hjactive, hjdegree⟩ :=
    Finset.mem_image.mp hdeltaMem
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hjactive).2
  have hcoeff :
      ∑ k, c k * (q k).1.coeff (m.degree (q j).1) = 0 := by
    have hval := congrArg (fun v : ι → ℝ ↦ v j) hc
    simpa [familyLeadingCoefficientMap] using hval
  have hsum := hcoeff
  rw [Finset.sum_eq_single j] at hsum
  · have hjval : (q j).1 ≠ 0 := by
      intro hzero
      exact hne j (Subtype.ext hzero)
    have hjlead :
        (q j).1.coeff (m.degree (q j).1) ≠ 0 :=
      m.coeff_degree_ne_zero_iff.mpr hjval
    exact hjc ((mul_eq_zero.mp hsum).resolve_right hjlead)
  · intro k _hk hkj
    by_cases hck : c k = 0
    · simp [hck]
    · have hkactive : k ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
      have hkdegreeMem :
          m.toSyn (m.degree (q k).1) ∈ degrees :=
        Finset.mem_image.mpr ⟨k, hkactive, rfl⟩
      have hleDelta :
          m.toSyn (m.degree (q k).1) ≤ delta :=
        Finset.le_max' degrees _ hkdegreeMem
      have hle :
          m.toSyn (m.degree (q k).1) ≤
            m.toSyn (m.degree (q j).1) := by
        simpa [hjdegree] using hleDelta
      have hdegreeNe :
          m.degree (q k).1 ≠ m.degree (q j).1 := by
        intro heq
        exact hkj (hinj heq)
      have hsynNe :
          m.toSyn (m.degree (q k).1) ≠
            m.toSyn (m.degree (q j).1) := by
        intro heq
        exact hdegreeNe (m.toSyn.injective heq)
      have hlt :
          m.degree (q k).1 ≺[m] m.degree (q j).1 :=
        lt_of_le_of_ne hle hsynNe
      rw [m.coeff_eq_zero_of_lt hlt, mul_zero]
  · simp

/-- The leading monomial of a nontrivial finite linear combination is the
largest leading monomial carrying a nonzero coefficient. -/
theorem exists_lexDegree_sum_eq_of_active
    {d : ℕ}
    {ι : Type*} [Fintype ι]
    (q : ι → Form d) (hne : ∀ i, q i ≠ 0)
    (hinj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1))
    (c : ι → ℝ)
    (hactive : (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty) :
    ∃ j : ι, c j ≠ 0 ∧
      MonomialOrder.lex.degree (∑ i, c i • q i).1 =
        MonomialOrder.lex.degree (q j).1 := by
  classical
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let active : Finset ι := Finset.univ.filter (fun i ↦ c i ≠ 0)
  let degrees : Finset m.syn :=
    active.image (fun i ↦ m.toSyn (m.degree (q i).1))
  have hdegrees : degrees.Nonempty := hactive.image _
  let delta : m.syn := degrees.max' hdegrees
  have hdeltaMem : delta ∈ degrees :=
    Finset.max'_mem degrees hdegrees
  obtain ⟨j, hjactive, hjdegree⟩ :=
    Finset.mem_image.mp hdeltaMem
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hjactive).2
  let coeffMap : Form d →ₗ[ℝ] ℝ :=
    (MvPolynomial.lcoeff ℝ (m.degree (q j).1)).comp
      (formSpace d).subtype
  have hcoeff :
      coeffMap (∑ i, c i • q i) =
        c j * (q j).1.coeff (m.degree (q j).1) := by
    simp only [map_sum, map_smul]
    rw [Finset.sum_eq_single j]
    · rfl
    · intro k _hk hkj
      by_cases hck : c k = 0
      · simp [hck]
      · have hkactive : k ∈ active :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
        have hkdegreeMem :
            m.toSyn (m.degree (q k).1) ∈ degrees :=
          Finset.mem_image.mpr ⟨k, hkactive, rfl⟩
        have hleDelta :
            m.toSyn (m.degree (q k).1) ≤ delta :=
          Finset.le_max' degrees _ hkdegreeMem
        have hle :
            m.toSyn (m.degree (q k).1) ≤
              m.toSyn (m.degree (q j).1) := by
          simpa [hjdegree] using hleDelta
        have hdegreeNe :
            m.degree (q k).1 ≠ m.degree (q j).1 := by
          intro heq
          exact hkj (hinj heq)
        have hsynNe :
            m.toSyn (m.degree (q k).1) ≠
              m.toSyn (m.degree (q j).1) := by
          intro heq
          exact hdegreeNe (m.toSyn.injective heq)
        have hlt :
            m.degree (q k).1 ≺[m] m.degree (q j).1 :=
          lt_of_le_of_ne hle hsynNe
        change c k * (q k).1.coeff (m.degree (q j).1) = 0
        rw [m.coeff_eq_zero_of_lt hlt, mul_zero]
    · simp
  have hjval : (q j).1 ≠ 0 := by
    intro hzero
    exact hne j (Subtype.ext hzero)
  have hjlead :
      (q j).1.coeff (m.degree (q j).1) ≠ 0 :=
    m.coeff_degree_ne_zero_iff.mpr hjval
  have htargetMem :
      m.degree (q j).1 ∈ (∑ i, c i • q i).1.support := by
    rw [MvPolynomial.mem_support_iff]
    change coeffMap (∑ i, c i • q i) ≠ 0
    rw [hcoeff]
    exact mul_ne_zero hjc hjlead
  have hlower :
      m.toSyn (m.degree (q j).1) ≤
        m.toSyn (m.degree (∑ i, c i • q i).1) :=
    m.le_degree htargetMem
  have hdegreeSum := m.degree_sum_le
    (s := Finset.univ) (f := fun i ↦ c i • (q i).1)
  have hsup :
      Finset.univ.sup
          (fun i ↦ m.toSyn (m.degree (c i • (q i).1))) ≤
        m.toSyn (m.degree (q j).1) := by
    apply Finset.sup_le
    intro k _hk
    by_cases hck : c k = 0
    · simp [hck]
    · have hkactive : k ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
      have hkdegreeMem :
          m.toSyn (m.degree (q k).1) ∈ degrees :=
        Finset.mem_image.mpr ⟨k, hkactive, rfl⟩
      have hleDelta :
          m.toSyn (m.degree (q k).1) ≤ delta :=
        Finset.le_max' degrees _ hkdegreeMem
      have hle :
          m.toSyn (m.degree (q k).1) ≤
            m.toSyn (m.degree (q j).1) := by
        simpa [hjdegree] using hleDelta
      exact m.degree_smul_le.trans hle
  have hupper :
      m.toSyn (m.degree (∑ i, c i • q i).1) ≤
        m.toSyn (m.degree (q j).1) := by
    have hcoerce :
        (∑ i, c i • q i).1 = ∑ i, c i • (q i).1 := by
      simp
    rw [hcoerce]
    exact hdegreeSum.trans hsup
  refine ⟨j, hjc, ?_⟩
  exact m.toSyn.injective (le_antisymm hupper hlower)

private theorem linearIndependent_finsetSubtype_of_injective_lexDegree
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    LinearIndependent ℝ (fun i : S ↦ (i.1 : Q)) := by
  classical
  let q : S → Form 3 := fun i ↦ (i.1 : Form 3)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  have hqLI : LinearIndependent ℝ q :=
    linearIndependent_forms_of_injective_lexDegree q hqne hqdegree
  apply LinearIndependent.of_comp Q.subtype
  simpa [q] using hqLI

/-- Projection onto the coefficient coordinates labeled by the original
echelon leading monomials. -/
private def finsetLeadingProjection
    (Q : Submodule ℝ (Form 3)) (S : Finset Q) :
    Q →ₗ[ℝ] (S → ℝ) :=
  (familyLeadingCoefficientMap (fun i : S ↦ (i.1 : Form 3))).comp Q.subtype

@[simp] private theorem finsetLeadingProjection_apply
    (Q : Submodule ℝ (Form 3)) (S : Finset Q)
    (f : Q) (i : S) :
    finsetLeadingProjection Q S f i =
      (f.1 : Form 3).1.coeff
        (MonomialOrder.lex.degree ((i.1 : Form 3).1)) := rfl

set_option maxHeartbeats 1600000 in
private theorem finsetLeadingProjection_injective
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    Function.Injective (finsetLeadingProjection Q S) := by
  classical
  let q : S → Form 3 := fun i ↦ (i.1 : Form 3)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  let b : S → Q := fun i ↦ i.1
  have hbspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply (linearIndependent_finsetSubtype_of_injective_lexDegree
      Q S hSne hSdegree).span_eq_top_of_card_eq_finrank'
    simpa using hScard
  have hpiLI : LinearIndependent ℝ (finsetLeadingProjection Q S ∘ b) := by
    simpa [finsetLeadingProjection, b, q] using
      (linearIndependent_familyLeadingCoefficientMap q hqne hqdegree)
  exact LinearMap.injective_of_linearIndependent hbspan hpiLI

/-- The leading-coefficient projection, regarded as an equivalence after
the dimension count. -/
private noncomputable def finsetLeadingEquiv
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    Q ≃ₗ[ℝ] (S → ℝ) := by
  have hdim :
      Module.finrank ℝ Q = Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simpa using hScard.symm
  exact (finsetLeadingProjection Q S).linearEquivOfInjective
    (finsetLeadingProjection_injective Q S hScard hSne hSdegree)
    hdim

private theorem finsetLeadingEquiv_apply
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S)
    (f : Q) :
    finsetLeadingEquiv Q S hScard hSne hSdegree f =
      finsetLeadingProjection Q S f := by
  simp only [finsetLeadingEquiv, LinearMap.linearEquivOfInjective_apply]

/-- The inverse images of the standard coefficient vectors. -/
private noncomputable def reducedCubicFamily
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    S → Q := fun i ↦
  (finsetLeadingEquiv Q S hScard hSne hSdegree).symm (Pi.single i 1)

private theorem reducedCubicFamily_coeff
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S)
    (i j : S) :
    (((reducedCubicFamily Q S hScard hSne hSdegree i).1 : Form 3).1.coeff
        (MonomialOrder.lex.degree ((j.1 : Form 3).1))) =
      (Pi.single i (1 : ℝ) : S → ℝ) j := by
  have h := congrArg (fun v : S → ℝ ↦ v j)
    ((finsetLeadingEquiv Q S hScard hSne hSdegree).apply_symm_apply
      (Pi.single i 1))
  simpa only [finsetLeadingEquiv_apply, finsetLeadingProjection_apply,
    reducedCubicFamily] using h

private theorem reducedCubicFamily_ne
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S)
    (i : S) :
    reducedCubicFamily Q S hScard hSne hSdegree i ≠ 0 := by
  intro hzero
  have h := reducedCubicFamily_coeff Q S hScard hSne hSdegree i i
  rw [hzero] at h
  simp at h

private theorem linearIndependent_reducedCubicFamily
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    LinearIndependent ℝ (reducedCubicFamily Q S hScard hSne hSdegree) := by
  classical
  apply LinearIndependent.of_comp
    (finsetLeadingEquiv Q S hScard hSne hSdegree).toLinearMap
  have hcomp :
      (finsetLeadingEquiv Q S hScard hSne hSdegree).toLinearMap ∘
          reducedCubicFamily Q S hScard hSne hSdegree =
        fun i : S ↦ Pi.single i (1 : ℝ) := by
    funext i
    simpa only [Function.comp_apply, reducedCubicFamily] using
      (finsetLeadingEquiv Q S hScard hSne hSdegree).apply_symm_apply
        (Pi.single i 1)
  rw [hcomp]
  exact Pi.linearIndependent_single_one S ℝ

set_option maxHeartbeats 1600000 in
private theorem exists_lexDegree_eq_finset_member
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S)
    (f : Q) (hf : f ≠ 0) :
    ∃ k : S,
      MonomialOrder.lex.degree ((f.1 : Form 3).1) =
        MonomialOrder.lex.degree ((k.1 : Form 3).1) := by
  classical
  let q : S → Form 3 := fun i ↦ (i.1 : Form 3)
  have hqne : ∀ i, q i ≠ 0 := fun i ↦ hSne i.1 i.2
  have hqdegree : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 hij
  let b : S → Q := fun i ↦ i.1
  have hbLI : LinearIndependent ℝ b := by
    simpa [b] using
      (linearIndependent_finsetSubtype_of_injective_lexDegree
        Q S hSne hSdegree)
  have hbspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply hbLI.span_eq_top_of_card_eq_finrank'
    simpa using hScard
  have hfmem : f ∈ Submodule.span ℝ (Set.range b) := by
    rw [hbspan]
    trivial
  obtain ⟨c, hsumQ⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hfmem
  have hcne : c ≠ 0 := by
    intro hzero
    apply hf
    rw [← hsumQ, hzero]
    simp
  have hcne' : ∃ j, c j ≠ 0 := by
    by_contra hall
    apply hcne
    funext j
    by_contra hj
    exact hall ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hcne'
  have hactive :
      (Finset.univ.filter fun j ↦ c j ≠ 0).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨k, _hck, hkdegree⟩ :=
    exists_lexDegree_sum_eq_of_active q hqne hqdegree c hactive
  have hsum : ∑ j, c j • q j = (f.1 : Form 3) := by
    have hval := congrArg Q.subtype hsumQ
    simpa [b, q] using hval
  rw [hsum] at hkdegree
  exact ⟨k, hkdegree⟩

private theorem reducedCubicFamily_degree
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S)
    (i : S) :
    MonomialOrder.lex.degree
        (((reducedCubicFamily Q S hScard hSne hSdegree i).1 : Form 3).1) =
      MonomialOrder.lex.degree ((i.1 : Form 3).1) := by
  let r := reducedCubicFamily Q S hScard hSne hSdegree
  obtain ⟨k, hkdegree⟩ := exists_lexDegree_eq_finset_member
    Q S hScard hSne hSdegree (r i)
      (reducedCubicFamily_ne Q S hScard hSne hSdegree i)
  have hleadNe :
      (((r i).1 : Form 3).1.coeff
          (MonomialOrder.lex.degree (((r i).1 : Form 3).1))) ≠ 0 := by
    apply MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr
    intro hzero
    exact reducedCubicFamily_ne Q S hScard hSne hSdegree i
      (Subtype.ext (Subtype.ext hzero))
  rw [hkdegree,
    reducedCubicFamily_coeff Q S hScard hSne hSdegree i k] at hleadNe
  have hik : i = k := by
    by_contra hik
    simp [hik] at hleadNe
  simpa only [hik] using hkdegree

/-- Reduce a specified echelon finset without changing any of its leading
exponents.  This supplied-family version lets the finite shadow
classification and the coefficient-level equality argument use exactly the
same indexing set. -/
theorem exists_reduced_cubic_family_of_echelon_finset
    (Q : Submodule ℝ (Form 3))
    (S : Finset Q)
    (hScard : S.card = Module.finrank ℝ Q)
    (hSne : ∀ q ∈ S, (q.1 : Form 3) ≠ 0)
    (hSdegree : Set.InjOn
      (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S) :
    ∃ r : S → Q,
      (∀ i, r i ≠ 0) ∧
      (∀ i,
        MonomialOrder.lex.degree ((r i).1 : Form 3).1 =
          MonomialOrder.lex.degree ((i.1 : Form 3).1)) ∧
      (∀ i j,
        ((r i).1 : Form 3).1.coeff
            (MonomialOrder.lex.degree ((j.1 : Form 3).1)) =
          (Pi.single i (1 : ℝ) : S → ℝ) j) ∧
      LinearIndependent ℝ r := by
  let r := reducedCubicFamily Q S hScard hSne hSdegree
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ reducedCubicFamily_ne Q S hScard hSne hSdegree i
  · exact fun i ↦ reducedCubicFamily_degree Q S hScard hSne hSdegree i
  · exact fun i j ↦
      reducedCubicFamily_coeff Q S hScard hSne hSdegree i j
  · exact linearIndependent_reducedCubicFamily Q S hScard hSne hSdegree

/-- A reduced echelon family for `Q`: its coefficient matrix at its own
leading monomials is the identity.  The indexing finset is retained because
its original leading exponents canonically label the reduced family. -/
theorem exists_reduced_cubic_basis
    (Q : Submodule ℝ (Form 3))
    (hQpos : 0 < Module.finrank ℝ Q) :
    ∃ (S : Finset Q) (r : S → Q),
      S.card = Module.finrank ℝ Q ∧
      (∀ i, r i ≠ 0) ∧
      Function.Injective
        (fun i ↦ MonomialOrder.lex.degree ((r i).1 : Form 3).1) ∧
      (∀ i j,
        ((r i).1 : Form 3).1.coeff
            (MonomialOrder.lex.degree ((r j).1 : Form 3).1) =
          (Pi.single i (1 : ℝ) : S → ℝ) j) ∧
      LinearIndependent ℝ r := by
  classical
  obtain ⟨S, hScard, hSne, hSdegree⟩ :=
    exists_finset_basis_with_injective_lexDegree Q
  have hSnonempty : S.Nonempty := by
    rw [← Finset.card_pos, hScard]
    exact hQpos
  let r := reducedCubicFamily Q S hScard hSne hSdegree
  have hrne : ∀ i, r i ≠ 0 := fun i ↦
    hSnonempty.elim fun _ _ ↦
      reducedCubicFamily_ne Q S hScard hSne hSdegree i
  have hrdegree : ∀ i,
      MonomialOrder.lex.degree ((r i).1 : Form 3).1 =
        MonomialOrder.lex.degree ((i.1 : Form 3).1) := fun i ↦
    reducedCubicFamily_degree Q S hScard hSne hSdegree i
  have hrdegreeInj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree ((r i).1 : Form 3).1) := by
    intro i j hij
    apply Subtype.ext
    exact hSdegree i.2 j.2 (by
      simpa [hrdegree i, hrdegree j] using hij)
  have hrLI : LinearIndependent ℝ r :=
    linearIndependent_reducedCubicFamily
      Q S hScard hSne hSdegree
  refine ⟨S, r, hScard, hrne, hrdegreeInj, ?_, hrLI⟩
  intro i j
  rw [hrdegree j]
  exact reducedCubicFamily_coeff Q S hScard hSne hSdegree i j

end TernarySextic
