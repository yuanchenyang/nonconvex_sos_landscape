import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroRankOneNormalForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! # Five vectors in a one-head/four-tail normal form

This is the finite-dimensional linear algebra used by the exceptional
essential rank-one chart.  If five independent vectors all have the form
`alpha_i q + f_i`, with the tails in a space of dimension at most four and
`q` outside that tail space, then the five vectors span both the head and
the entire tail.  Consequently there are coefficient vectors selecting
`q` alone and selecting any prescribed tail alone.
-/

/-- Five independent head-tail vectors cannot have their head in a tail
space of dimension at most four. -/
theorem head_not_mem_tail_of_five_independent_decomposition
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (g : Fin 5 → V) (F : Submodule K V) (q : V)
    (alpha : Fin 5 → K) (f : Fin 5 → V)
    (hg : LinearIndependent K g)
    (hF : Module.finrank K F ≤ 4)
    (hf : ∀ i, f i ∈ F)
    (hdecomp : ∀ i, g i = alpha i • q + f i) :
    q ∉ F := by
  intro hq
  have hspanLe : Submodule.span K (Set.range g) ≤ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hdecomp i]
    exact F.add_mem (F.smul_mem (alpha i) hq) (hf i)
  have hspanDim : Module.finrank K
      (Submodule.span K (Set.range g)) = 5 := by
    rw [finrank_span_eq_card hg]
    simp
  have hmono := Submodule.finrank_mono hspanLe
  rw [hspanDim] at hmono
  omega

/-- The span of five independent head-tail vectors is the full head-plus-tail
space. -/
theorem span_five_eq_span_singleton_sup_tail
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (g : Fin 5 → V) (F : Submodule K V) (q : V)
    (alpha : Fin 5 → K) (f : Fin 5 → V)
    (hg : LinearIndependent K g)
    (hF : Module.finrank K F ≤ 4)
    (hq : q ∉ F)
    (hf : ∀ i, f i ∈ F)
    (hdecomp : ∀ i, g i = alpha i • q + f i) :
    Submodule.span K (Set.range g) = (K ∙ q) ⊔ F := by
  have hqNe : q ≠ 0 := by
    intro hzero
    apply hq
    rw [hzero]
    exact F.zero_mem
  have hle : Submodule.span K (Set.range g) ≤ (K ∙ q) ⊔ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hdecomp i]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left
        (Submodule.smul_mem _ (alpha i)
          (Submodule.mem_span_singleton_self q)))
      (Submodule.mem_sup_right (hf i))
  have hspan : Module.finrank K (Submodule.span K (Set.range g)) = 5 := by
    rw [finrank_span_eq_card hg]
    simp
  have hsupUpper : Module.finrank K ↥((K ∙ q) ⊔ F) ≤ 5 := by
    calc
      Module.finrank K ↥((K ∙ q) ⊔ F) ≤
          Module.finrank K (K ∙ q) + Module.finrank K F := by
        exact Submodule.finrank_add_le_finrank_add_finrank (K ∙ q) F
      _ ≤ 1 + 4 := by
        rw [finrank_span_singleton hqNe]
        omega
      _ = 5 := by omega
  have hsupLower : 5 ≤ Module.finrank K ↥((K ∙ q) ⊔ F) := by
    rw [← hspan]
    exact Submodule.finrank_mono hle
  have hdim : Module.finrank K (Submodule.span K (Set.range g)) =
      Module.finrank K ↥((K ∙ q) ⊔ F) := by
    rw [hspan]
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

private theorem scalar_eq_zero_of_smul_mem_tail
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Submodule K V) (q : V) (hq : q ∉ F)
    (a : K) (ha : a • q ∈ F) : a = 0 := by
  by_contra haNe
  apply hq
  have hscaled : a⁻¹ • (a • q) ∈ F := F.smul_mem a⁻¹ ha
  simpa [smul_smul, haNe] using hscaled

/-- Coefficients selecting the distinguished head vector have head scalar
one and zero tail. -/
theorem exists_five_coefficients_selecting_head
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (g : Fin 5 → V) (F : Submodule K V) (q : V)
    (alpha : Fin 5 → K) (f : Fin 5 → V)
    (hg : LinearIndependent K g)
    (hF : Module.finrank K F ≤ 4)
    (hq : q ∉ F)
    (hf : ∀ i, f i ∈ F)
    (hdecomp : ∀ i, g i = alpha i • q + f i) :
    ∃ d : Fin 5 → K,
      (∑ i, d i • g i) = q ∧
      (∑ i, d i * alpha i) = 1 ∧
      (∑ i, d i • f i) = 0 := by
  have hspan := span_five_eq_span_singleton_sup_tail
    g F q alpha f hg hF hq hf hdecomp
  have hqSpan : q ∈ Submodule.span K (Set.range g) := by
    rw [hspan]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self q)
  rw [← Fintype.range_linearCombination] at hqSpan
  obtain ⟨d, hd⟩ := hqSpan
  have hdSum : (∑ i, d i • g i) = q := by
    simpa [Fintype.linearCombination_apply] using hd
  let A : K := ∑ i, d i * alpha i
  let tail : V := ∑ i, d i • f i
  have htail : tail ∈ F := by
    exact Submodule.sum_mem _ fun i _hi ↦ F.smul_mem (d i) (hf i)
  have hdecompSum : (∑ i, d i • g i) = A • q + tail := by
    simp only [hdecomp, smul_add, Finset.sum_add_distrib, A, tail]
    congr 1
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [smul_smul]
  have hheadDiff : (1 - A) • q ∈ F := by
    have heq : (1 - A) • q = tail := by
      rw [hdSum] at hdecompSum
      rw [sub_smul, one_smul, sub_eq_iff_eq_add, add_comm]
      exact hdecompSum
    rw [heq]
    exact htail
  have hA : A = 1 := by
    have hz := scalar_eq_zero_of_smul_mem_tail F q hq (1 - A) hheadDiff
    exact (sub_eq_zero.mp hz).symm
  have htailZero : tail = 0 := by
    rw [hdSum, hA, one_smul] at hdecompSum
    apply add_left_cancel (a := q)
    simpa using hdecompSum.symm
  exact ⟨d, hdSum, hA, htailZero⟩

/-- Every prescribed tail vector has coefficients with zero head scalar and
the requested tail sum. -/
theorem exists_five_coefficients_selecting_tail
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (g : Fin 5 → V) (F : Submodule K V) (q : V)
    (alpha : Fin 5 → K) (f : Fin 5 → V)
    (hg : LinearIndependent K g)
    (hF : Module.finrank K F ≤ 4)
    (hq : q ∉ F)
    (hf : ∀ i, f i ∈ F)
    (hdecomp : ∀ i, g i = alpha i • q + f i)
    (y : V) (hy : y ∈ F) :
    ∃ c : Fin 5 → K,
      (∑ i, c i • g i) = y ∧
      (∑ i, c i * alpha i) = 0 ∧
      (∑ i, c i • f i) = y := by
  have hspan := span_five_eq_span_singleton_sup_tail
    g F q alpha f hg hF hq hf hdecomp
  have hySpan : y ∈ Submodule.span K (Set.range g) := by
    rw [hspan]
    exact Submodule.mem_sup_right hy
  rw [← Fintype.range_linearCombination] at hySpan
  obtain ⟨c, hc⟩ := hySpan
  have hcSum : (∑ i, c i • g i) = y := by
    simpa [Fintype.linearCombination_apply] using hc
  let A : K := ∑ i, c i * alpha i
  let tail : V := ∑ i, c i • f i
  have htail : tail ∈ F := by
    exact Submodule.sum_mem _ fun i _hi ↦ F.smul_mem (c i) (hf i)
  have hdecompSum : (∑ i, c i • g i) = A • q + tail := by
    simp only [hdecomp, smul_add, Finset.sum_add_distrib, A, tail]
    congr 1
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [smul_smul]
  have hAq : A • q ∈ F := by
    have heq : A • q = y - tail := by
      rw [hcSum] at hdecompSum
      rw [eq_sub_iff_add_eq]
      exact hdecompSum.symm
    rw [heq]
    exact F.sub_mem hy htail
  have hA : A = 0 := scalar_eq_zero_of_smul_mem_tail F q hq A hAq
  have htailEq : tail = y := by
    rw [hcSum, hA, zero_smul, zero_add] at hdecompSum
    exact hdecompSum.symm
  exact ⟨c, hcSum, hA, htailEq⟩

end TernarySextic
