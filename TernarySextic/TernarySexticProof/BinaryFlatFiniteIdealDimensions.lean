import TernarySextic.TernarySexticProof.BinaryFlat22NonrealRangeFiber

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace TernarySextic

/-! # Finite-dimensional ideal and quotient bookkeeping -/

/-- The real kernel of a quotient map is the underlying real subspace of
the quotient ideal. -/
theorem ker_idealQuotientMk_toLinearMap_eq_restrictScalars
    {A : Type*} [CommRing A] [Algebra ℝ A]
    (I : Ideal A) :
    LinearMap.ker (Ideal.Quotient.mkₐ ℝ I).toLinearMap =
      I.restrictScalars ℝ := by
  ext x
  change Ideal.Quotient.mk I x = 0 ↔ x ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem

/-- If a finite real algebra has dimension three and a quotient has
dimension two, the underlying real subspace of the quotient ideal has
dimension one. -/
theorem finrank_restrictScalars_ideal_eq_one_of_three_two
    {A : Type*} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A]
    (I : Ideal A)
    (hA : Module.finrank ℝ A = 3)
    (hK : Module.finrank ℝ (A ⧸ I) = 2) :
    Module.finrank ℝ (I.restrictScalars ℝ) = 1 := by
  let q := (Ideal.Quotient.mkₐ ℝ I).toLinearMap
  have hsurjective : Function.Surjective q :=
    Ideal.Quotient.mkₐ_surjective ℝ I
  have hrange : LinearMap.range q = ⊤ :=
    LinearMap.range_eq_top.mpr hsurjective
  have hrank := q.finrank_range_add_finrank_ker
  rw [hrange, finrank_top,
    ker_idealQuotientMk_toLinearMap_eq_restrictScalars,
    hK, hA] at hrank
  omega

/-- A one-dimensional subspace of a real vector space is spanned by one
nonzero ambient vector. -/
theorem exists_nonzero_span_singleton_of_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (W : Submodule ℝ V)
    (hW : Module.finrank ℝ W = 1) :
    ∃ x : V, x ≠ 0 ∧ W = ℝ ∙ x := by
  have hpos : 0 < Module.finrank ℝ W := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hxCoe : (x : V) ≠ 0 := by
    intro hzero
    exact hx (Subtype.ext hzero)
  have hle : ℝ ∙ (x : V) ≤ W :=
    (Submodule.span_singleton_le_iff_mem (x : V) W).2 x.2
  have hdim : Module.finrank ℝ (ℝ ∙ (x : V)) =
      Module.finrank ℝ W := by
    rw [Submodule.finrank_span_singleton hxCoe, hW]
  exact ⟨x, hxCoe,
    (Submodule.eq_of_le_of_finrank_eq hle hdim).symm⟩

end TernarySextic
