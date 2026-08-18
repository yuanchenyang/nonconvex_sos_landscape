import TernarySextic.TernarySexticProof.ExactKernelGluing
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- Coordinatewise reduction of a coefficient vector at a maximal ideal. -/
def maximalResidueVector
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (c : Fin 5 → R) :
    Fin 5 → R ⧸ m.asIdeal :=
  fun i ↦ Ideal.Quotient.mk m.asIdeal (c i)

/-- Locally nonisotropic relation vectors, together with exact
selector-supported global lifts, produce one exact global relation whose
coordinate sum of squares is a unit.  The sharp real/nonreal dimension
criterion furnishing the local vectors is proved in `RealResidue`. -/
theorem exists_mem_submodule_with_inverse_of_local_nonisotropic_relation_spaces
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (S : Submodule R (Fin 5 → R))
    (W : ∀ m : MaximalSpectrum R,
      Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal))
    (hlocal : ∀ m : MaximalSpectrum R,
      ∃ d : Fin 5 → R ⧸ m.asIdeal,
        d ∈ W m ∧ coefficientSumSq d ≠ 0)
    (hlift : ∀ (m : MaximalSpectrum R)
      (d : Fin 5 → R ⧸ m.asIdeal), d ∈ W m →
      ∃ e : Fin 5 → R,
        e ∈ S ∧
        maximalResidueVector m e = d ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m →
          ∀ i : Fin 5, e i ∈ m'.asIdeal) :
    ∃ c : Fin 5 → R, ∃ zInv : R,
      c ∈ S ∧ zInv * coefficientSumSq c = 1 := by
  apply exists_mem_submodule_with_inverse_of_residue_lifts_of_finite_real_algebra S
  intro m
  obtain ⟨d, hdW, hdne⟩ := hlocal m
  obtain ⟨e, heS, heq, heoff⟩ := hlift m d hdW
  refine ⟨e, heS, ?_, heoff⟩
  intro hesq
  apply hdne
  have hzero : Ideal.Quotient.mk m.asIdeal (coefficientSumSq e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hesq
  calc
    coefficientSumSq d =
        ∑ i : Fin 5, (Ideal.Quotient.mk m.asIdeal (e i)) ^ 2 := by
      rw [coefficientSumSq]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← heq]
      rfl
    _ = Ideal.Quotient.mk m.asIdeal (coefficientSumSq e) := by
      simp [coefficientSumSq]
    _ = 0 := hzero

end TernarySextic
