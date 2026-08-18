import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Spectrum.Maximal.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- The quadratic weight attached to a finite coefficient vector. -/
def coefficientSumSq {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (c : n → R) : R :=
  ∑ i, (c i) ^ 2

/-- An element avoiding every maximal ideal of a commutative ring is a
unit.  This form is convenient after gluing nonisotropic residue vectors. -/
theorem isUnit_of_not_mem_maximal
    {R : Type*} [CommRing R] {z : R}
    (hz : ∀ m : MaximalSpectrum R, z ∉ m.asIdeal) :
    IsUnit z := by
  by_contra hunit
  have hproper : Ideal.span ({z} : Set R) ≠ ⊤ :=
    Ideal.span_singleton_ne_top hunit
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  let m' : MaximalSpectrum R := ⟨m, hm⟩
  have hzSpan : z ∈ Ideal.span ({z} : Set R) :=
    Ideal.subset_span (Set.mem_singleton z)
  exact hz m' (hle hzSpan)

section FiniteMaximalSpectrum

variable {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
variable {n : Type*} [Fintype n]

/-- Exact global lifts of locally nonisotropic vectors can be added using
maximal-ideal selector support.  Their sum remains in the prescribed
submodule and has a unit sum of squares. -/
theorem exists_mem_submodule_with_inverse_of_residue_lifts
    (W : Submodule R (n → R))
    (hlift : ∀ m : MaximalSpectrum R,
      ∃ d : n → R,
        d ∈ W ∧
        coefficientSumSq d ∉ m.asIdeal ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m →
          ∀ i : n, d i ∈ m'.asIdeal) :
    ∃ c : n → R, ∃ zInv : R,
      c ∈ W ∧ zInv * coefficientSumSq c = 1 := by
  classical
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  choose d hdW hdnoniso hdoff using hlift
  let c : n → R := fun i ↦ ∑ m : MaximalSpectrum R, d m i
  have hcW : c ∈ W := by
    have hsum : (∑ m : MaximalSpectrum R, d m) ∈ W :=
      Submodule.sum_mem W fun m _hm ↦ hdW m
    have hcEq : c = ∑ m : MaximalSpectrum R, d m := by
      funext i
      simp [c]
    rw [hcEq]
    exact hsum
  have hcAvoids : ∀ m : MaximalSpectrum R,
      coefficientSumSq c ∉ m.asIdeal := by
    intro m hcm
    have hcoord : ∀ i : n, c i - d m i ∈ m.asIdeal := by
      intro i
      have hsum :
          (∑ m' ∈ (Finset.univ.erase m), d m' i) ∈ m.asIdeal := by
        exact Submodule.sum_mem m.asIdeal fun m' hm' ↦ by
          exact hdoff m' m (by
            exact Ne.symm (by simpa [Finset.mem_erase] using hm')) i
      have hcSplit :
          c i = d m i + ∑ m' ∈ (Finset.univ.erase m), d m' i := by
        rw [show c i = ∑ m' : MaximalSpectrum R, d m' i by rfl]
        exact (Finset.add_sum_erase Finset.univ (fun m' ↦ d m' i)
          (Finset.mem_univ m)).symm
      rw [hcSplit, add_sub_cancel_left]
      exact hsum
    have hsquareDiff : ∀ i : n,
        (c i) ^ 2 - (d m i) ^ 2 ∈ m.asIdeal := by
      intro i
      rw [sq_sub_sq]
      exact m.asIdeal.mul_mem_left (c i + d m i) (hcoord i)
    have hsumDiff : coefficientSumSq c - coefficientSumSq (d m) ∈ m.asIdeal := by
      rw [coefficientSumSq, coefficientSumSq, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem m.asIdeal fun i _hi ↦ hsquareDiff i
    have hdmem : coefficientSumSq (d m) ∈ m.asIdeal := by
      have hsub : coefficientSumSq c -
          (coefficientSumSq c - coefficientSumSq (d m)) ∈ m.asIdeal :=
        m.asIdeal.sub_mem hcm hsumDiff
      simpa only [sub_sub_cancel] using hsub
    exact hdnoniso m hdmem
  obtain ⟨z, hz⟩ := isUnit_of_not_mem_maximal hcAvoids
  refine ⟨c, ↑(z⁻¹), hcW, ?_⟩
  rw [← hz]
  exact Units.inv_mul z

/-- Linear-map version of the preceding gluing theorem.  The resulting
coefficient vector is an exact global kernel vector, not merely a relation
after passage to every residue field. -/
theorem exists_exact_kernel_vector_with_inverse_of_residue_lifts
    {M : Type*} [AddCommGroup M] [Module R M]
    (T : (n → R) →ₗ[R] M)
    (hlift : ∀ m : MaximalSpectrum R,
      ∃ d : n → R,
        T d = 0 ∧
        coefficientSumSq d ∉ m.asIdeal ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m →
          ∀ i : n, d i ∈ m'.asIdeal) :
    ∃ c : n → R, ∃ zInv : R,
      T c = 0 ∧ zInv * coefficientSumSq c = 1 := by
  obtain ⟨c, zInv, hc, hz⟩ :=
    exists_mem_submodule_with_inverse_of_residue_lifts
      (LinearMap.ker T) (fun m ↦ by
        obtain ⟨d, hd, hn, hoff⟩ := hlift m
        exact ⟨d, hd, hn, hoff⟩)
  exact ⟨c, zInv, hc, hz⟩

end FiniteMaximalSpectrum

/-- A finite algebra over `ℝ` is Artinian, hence has finitely many maximal
ideals.  This wrapper supplies that finiteness instance automatically. -/
theorem exists_mem_submodule_with_inverse_of_residue_lifts_of_finite_real_algebra
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    {n : Type*} [Fintype n]
    (W : Submodule R (n → R))
    (hlift : ∀ m : MaximalSpectrum R,
      ∃ d : n → R,
        d ∈ W ∧
        coefficientSumSq d ∉ m.asIdeal ∧
        ∀ m' : MaximalSpectrum R, m' ≠ m →
          ∀ i : n, d i ∈ m'.asIdeal) :
    ∃ c : n → R, ∃ zInv : R,
      c ∈ W ∧ zInv * coefficientSumSq c = 1 := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite ℝ R
  exact exists_mem_submodule_with_inverse_of_residue_lifts W hlift

end TernarySextic
