import TernarySextic.TernarySexticProof.FiveCubicQuadraticSocleBound

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The finite-dimensional Koszul budget for five-cubic persistence

The degree-five strand of the three-coordinate Koszul complex for
`S / (L)` has dimensions

`6 → 15 → 15 → dim (S / (L))₅`.

Only a small linear-algebra consequence of that complex is needed.  If the
left kernel has dimension at most one, the first two arrows form a complex,
and the middle-right spot is exact, then the last arrow has rank at least
five.  This file isolates that dimension calculation from the quotient-form
and homogeneous-coordinate bookkeeping.
-/

/-- The numerical core of the degree-five Koszul argument. -/
theorem five_le_finrank_range_of_koszul_strand
    {C₃ C₂ C₁ C₀ : Type*}
    [AddCommGroup C₃] [Module ℝ C₃] [FiniteDimensional ℝ C₃]
    [AddCommGroup C₂] [Module ℝ C₂] [FiniteDimensional ℝ C₂]
    [AddCommGroup C₁] [Module ℝ C₁] [FiniteDimensional ℝ C₁]
    [AddCommGroup C₀] [Module ℝ C₀]
    (d₃ : C₃ →ₗ[ℝ] C₂) (d₂ : C₂ →ₗ[ℝ] C₁)
    (d₁ : C₁ →ₗ[ℝ] C₀)
    (hC₃ : Module.finrank ℝ C₃ = 6)
    (hC₂ : Module.finrank ℝ C₂ = 15)
    (hC₁ : Module.finrank ℝ C₁ = 15)
    (hker₃ : Module.finrank ℝ (LinearMap.ker d₃) ≤ 1)
    (hcomplex : LinearMap.range d₃ ≤ LinearMap.ker d₂)
    (hexact : LinearMap.range d₂ = LinearMap.ker d₁) :
    5 ≤ Module.finrank ℝ (LinearMap.range d₁) := by
  have hd₃ := d₃.finrank_range_add_finrank_ker
  have hrange₃ : 5 ≤ Module.finrank ℝ (LinearMap.range d₃) := by
    omega
  have hker₂ : 5 ≤ Module.finrank ℝ (LinearMap.ker d₂) :=
    hrange₃.trans (Submodule.finrank_mono hcomplex)
  have hd₂ := d₂.finrank_range_add_finrank_ker
  have hrange₂ : Module.finrank ℝ (LinearMap.range d₂) ≤ 10 := by
    omega
  have hker₁ : Module.finrank ℝ (LinearMap.ker d₁) ≤ 10 := by
    rw [← hexact]
    exact hrange₂
  have hd₁ := d₁.finrank_range_add_finrank_ker
  omega

/-- Variant retaining the exact dimension of the left kernel.  It records
the stronger bound `rank d₁ ≥ 6 - dim ker d₃` without natural-number
subtraction. -/
theorem six_le_finrank_range_add_finrank_leftKernel_of_koszul_strand
    {C₃ C₂ C₁ C₀ : Type*}
    [AddCommGroup C₃] [Module ℝ C₃] [FiniteDimensional ℝ C₃]
    [AddCommGroup C₂] [Module ℝ C₂] [FiniteDimensional ℝ C₂]
    [AddCommGroup C₁] [Module ℝ C₁] [FiniteDimensional ℝ C₁]
    [AddCommGroup C₀] [Module ℝ C₀]
    (d₃ : C₃ →ₗ[ℝ] C₂) (d₂ : C₂ →ₗ[ℝ] C₁)
    (d₁ : C₁ →ₗ[ℝ] C₀)
    (hC₃ : Module.finrank ℝ C₃ = 6)
    (hC₂ : Module.finrank ℝ C₂ = 15)
    (hC₁ : Module.finrank ℝ C₁ = 15)
    (hcomplex : LinearMap.range d₃ ≤ LinearMap.ker d₂)
    (hexact : LinearMap.range d₂ = LinearMap.ker d₁) :
    6 ≤ Module.finrank ℝ (LinearMap.range d₁) +
      Module.finrank ℝ (LinearMap.ker d₃) := by
  have hd₃ := d₃.finrank_range_add_finrank_ker
  have hrange₃le : Module.finrank ℝ (LinearMap.range d₃) ≤
      Module.finrank ℝ (LinearMap.ker d₂) :=
    Submodule.finrank_mono hcomplex
  have hd₂ := d₂.finrank_range_add_finrank_ker
  have hd₁ := d₁.finrank_range_add_finrank_ker
  rw [hexact] at hd₂
  omega

end TernarySextic
