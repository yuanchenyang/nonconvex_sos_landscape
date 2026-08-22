import TernarySextic.TernarySexticProof.BinaryFlatIdempotentRangeFiber
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationNonrealField

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace TernarySextic

/-! # Exact range fibers for the nonreal flat `(2,2)` residue

A flat operator algebra with Hilbert value two has real dimension two.  A
nonreal maximal residue field also has real dimension two.  Surjectivity of
the quotient map therefore forces it to be injective, so the maximal ideal
is zero.  This proves exact kernel base change at every nonreal residue of
the binary `(2,2)` branch. -/

/-- A quotient of the same finite dimension as its source has zero ideal. -/
theorem ideal_eq_bot_of_finrank_quotient_eq
    {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    [FiniteDimensional K R]
    (I : Ideal R)
    (hdim : Module.finrank K (R ⧸ I) = Module.finrank K R) :
    I = ⊥ := by
  have hsurjective : Function.Surjective
      (Ideal.Quotient.mkₐ K I).toLinearMap :=
    Ideal.Quotient.mkₐ_surjective K I
  have hinjective : Function.Injective
      (Ideal.Quotient.mkₐ K I).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim.symm).2 hsurjective
  have hker : RingHom.ker
      (Ideal.Quotient.mkₐ K I : R →+* R ⧸ I) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 hinjective
  simpa only [Ideal.Quotient.mkₐ_ker] using hker

/-- A two-dimensional real algebra whose residue field at a maximal ideal is
nonreal has that maximal ideal equal to zero. -/
theorem maximalIdeal_eq_bot_of_finrank_two_of_nonreal_residue
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (m : MaximalSpectrum R)
    (htotal : Module.finrank ℝ R = 2)
    (hnonreal :
      letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
      Module.finrank ℝ (R ⧸ m.asIdeal) ≠ 1) :
    m.asIdeal = ⊥ := by
  letI fieldK : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI finiteK : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  have hresidue : Module.finrank ℝ (R ⧸ m.asIdeal) = 2 :=
    finiteRealField_finrank_eq_two_of_ne_one hnonreal
  exact ideal_eq_bot_of_finrank_quotient_eq m.asIdeal
    (hresidue.trans htotal.symm)

/-- The real algebra structure on a maximal residue field of the flat
operator algebra, built from the explicit commutative ring and real algebra
structures of the flat operator algebra so that instance search does not
have to reconcile the subalgebra and adjoined-ring semiring structures. -/
@[reducible] def flatOperatorMaximalResidueAlgebra
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
  @Ideal.Quotient.algebra ℝ (FlatOperatorAlgebra hflat) _
    (instCommRingFlatOperatorAlgebra hflat).toRing
    (instAlgebraFlatOperatorAlgebra hflat) m.asIdeal _

/-- The residue field is nonreal, with the residue field and real algebra
structures installed explicitly before taking its real dimension. -/
def IsNonrealFlatOperatorMaximalResidue
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) : Prop :=
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  Module.finrank ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) ≠ 1

/-- At a nonreal maximal residue of a two-dimensional flat operator
algebra, the maximal ideal itself is zero. -/
theorem flatOperatorMaximalIdeal_eq_bot_of_hilbert_two_of_nonreal
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    m.asIdeal = ⊥ := by
  have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  exact @maximalIdeal_eq_bot_of_finrank_two_of_nonreal_residue
    (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
    (instAlgebraFlatOperatorAlgebra hflat)
    (instModuleFiniteFlatOperatorAlgebra hflat) m htotal hnonreal

/-- Equivalently, every nonreal maximal ideal in the flat `(2,2)` branch
has the idempotent generator zero. -/
theorem exists_idempotentGenerator_flatOperatorMaximalIdeal_of_hilbert_two_of_nonreal
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    ∃ e : FlatOperatorAlgebra hflat,
        IsIdempotentElem e ∧
          m.asIdeal = FlatOperatorAlgebra hflat ∙ e := by
  have hm := flatOperatorMaximalIdeal_eq_bot_of_hilbert_two_of_nonreal
    h2 m hnonreal
  refine ⟨0, ?_, ?_⟩
  · exact IsIdempotentElem.zero
  · rw [hm]
    refine le_antisymm bot_le ?_
    intro x hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_zero] at hr
    rw [← hr]
    exact Submodule.zero_mem _

/-- Thus every two-row relation which vanishes at a nonreal flat `(2,2)`
residue has an exact lift with the same residue vector. -/
theorem exists_exact_twoRow_kernel_same_residue_of_flat22_nonreal
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (T : (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[
      FlatOperatorAlgebra hflat] (Fin 2 → FlatOperatorAlgebra hflat))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : ∀ j : Fin 2, T c j ∈ m.asIdeal) :
    ∃ k : Fin 5 → FlatOperatorAlgebra hflat,
      T k = 0 ∧ maximalResidueVector m k = maximalResidueVector m c := by
  obtain ⟨e, he, hm⟩ :=
    exists_idempotentGenerator_flatOperatorMaximalIdeal_of_hilbert_two_of_nonreal
      h2 m hnonreal
  exact exists_exact_twoRow_kernel_same_residue_of_idempotentGenerator
    T m e he hm c hc

end TernarySextic
