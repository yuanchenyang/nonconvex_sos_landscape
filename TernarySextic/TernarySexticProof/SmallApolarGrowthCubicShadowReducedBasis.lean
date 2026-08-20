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

end TernarySextic
