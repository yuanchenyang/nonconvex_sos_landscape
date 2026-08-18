import TernarySextic.TernarySexticProof.LocalSyzygyGluing

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Elementary right-exactness for the fiber of the range of a linear map. -/

/-- If a vector maps into `m · range(T)`, it can be corrected by an
`m`-valued vector to become an exact global kernel vector.  Consequently
the correction has the same coordinates in the residue field. -/
theorem exists_exact_kernel_same_residue_of_range_mem_maximal_smul
    {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (T : (Fin 5 → R) →ₗ[R] M)
    (m : MaximalSpectrum R) (e : Fin 5 → R)
    (he : (⟨T e, ⟨e, rfl⟩⟩ : LinearMap.range T) ∈
      m.asIdeal • (⊤ : Submodule R (LinearMap.range T))) :
    ∃ k : Fin 5 → R,
      T k = 0 ∧ maximalResidueVector m k = maximalResidueVector m e := by
  have hcorrection : ∀ y : LinearMap.range T,
      y ∈ m.asIdeal • (⊤ : Submodule R (LinearMap.range T)) →
        ∃ w : Fin 5 → R, T w = y.1 ∧ ∀ i, w i ∈ m.asIdeal := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr n _hn
      obtain ⟨v, hv⟩ := n.2
      refine ⟨r • v, ?_, ?_⟩
      · rw [map_smul, hv]
        rfl
      · intro i
        change r * v i ∈ m.asIdeal
        exact m.asIdeal.mul_mem_right _ hr
    · intro x y hx hy
      obtain ⟨v, hv, hvm⟩ := hx
      obtain ⟨w, hw, hwm⟩ := hy
      refine ⟨v + w, ?_, ?_⟩
      · rw [map_add, hv, hw]
        rfl
      · intro i
        exact m.asIdeal.add_mem (hvm i) (hwm i)
  obtain ⟨w, hw, hwm⟩ := hcorrection ⟨T e, ⟨e, rfl⟩⟩ he
  refine ⟨e - w, ?_, ?_⟩
  · rw [map_sub, hw, sub_self]
  · funext i
    change Ideal.Quotient.mk m.asIdeal (e i - w i) =
      Ideal.Quotient.mk m.asIdeal (e i)
    have hwi : Ideal.Quotient.mk m.asIdeal (w i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hwm i)
    simp [hwi]

end TernarySextic
