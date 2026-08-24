import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import TernarySextic.TernarySexticDefs

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! A small algebraic positivity transfer.  This is the only local-algebra
input needed by the Frobenius component argument: it avoids any appeal to a
classification of finite real algebras. -/

/-- If a sum of squares `z` is invertible and the twisted square functional
`a ↦ tau (z*a^2)` is nonnegative, then the original square functional is
nonnegative.  The proof is the explicit identity
`x^2 = ∑ z * (w*c_i*x)^2`, where `w*z = 1`. -/
theorem sum_squares_inverse_transfers_nonneg
    {R : Type*} [CommRing R]
    {iota : Type*} [Fintype iota]
    (tau : R →+ ℝ) (c : iota → R) (z w : R)
    (hz : z = ∑ i, (c i) ^ 2)
    (hzw : z * w = 1)
    (htwisted : ∀ a : R, 0 ≤ tau (z * a ^ 2)) :
    ∀ x : R, 0 ≤ tau (x ^ 2) := by
  classical
  intro x
  have hdecomp :
      ∑ i : iota, z * (w * c i * x) ^ 2 = x ^ 2 := by
    calc
      ∑ i : iota, z * (w * c i * x) ^ 2 =
          z * w ^ 2 * x ^ 2 * ∑ i : iota, (c i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _hi
        ring
      _ = z * w ^ 2 * x ^ 2 * z := by rw [← hz]
      _ = (z * w) ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [hzw]; simp
  have hsum : 0 ≤ ∑ i : iota, tau (z * (w * c i * x) ^ 2) :=
    Finset.sum_nonneg (fun i _hi ↦ htwisted (w * c i * x))
  have htau :
      tau (x ^ 2) = ∑ i : iota, tau (z * (w * c i * x) ^ 2) := by
    rw [← map_sum, hdecomp]
  rw [htau]
  exact hsum

/-- Unit-packaged form of `sum_squares_inverse_transfers_nonneg`. -/
theorem sum_squares_unit_transfers_nonneg
    {R : Type*} [CommRing R]
    {iota : Type*} [Fintype iota]
    (tau : R →+ ℝ) (c : iota → R) (z : R)
    (hz : z = ∑ i, (c i) ^ 2)
    (hzUnit : IsUnit z)
    (htwisted : ∀ a : R, 0 ≤ tau (z * a ^ 2)) :
    ∀ x : R, 0 ≤ tau (x ^ 2) := by
  rcases hzUnit with ⟨zUnit, rfl⟩
  apply sum_squares_inverse_transfers_nonneg
    tau c (zUnit : R) (↑(zUnit⁻¹) : R) hz
  · simp
  · exact htwisted

end TernarySextic
