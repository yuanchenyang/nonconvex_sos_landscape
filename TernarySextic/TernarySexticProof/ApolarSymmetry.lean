import TernarySextic.TernarySexticProof.Apolar

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The two arguments of the apolar pairing have the same rank.  The
underlying finite-dimensional fact is that a linear map and its dual have
the same rank. -/

private theorem finrank_range_flip_eq
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (B : V →ₗ[ℝ] Module.Dual ℝ W) :
    Module.finrank ℝ (LinearMap.range B.flip) =
      Module.finrank ℝ (LinearMap.range B) := by
  change Module.finrank ℝ
      (LinearMap.range
        (B.dualMap.comp (Module.evalEquiv ℝ W).toLinearMap)) = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range B

private theorem apolarPairingAt_flip
    (lambda : ApolarFunctional) (a b : ℕ) :
    (apolarPairingAt lambda a b).flip = apolarPairingAt lambda b a := by
  ext g f
  simp only [LinearMap.flip_apply, apolarPairingAt_apply]
  rw [mul_comm]

/-- Symmetry of the apolar Hilbert function. -/
theorem apolarHilbertValue_comm
    (lambda : ApolarFunctional) (a b : ℕ) :
    apolarHilbertValue lambda a b = apolarHilbertValue lambda b a := by
  unfold apolarHilbertValue
  rw [← apolarPairingAt_flip lambda a b]
  exact (finrank_range_flip_eq (apolarPairingAt lambda a b)).symm

end TernarySextic
