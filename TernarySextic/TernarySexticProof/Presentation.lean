import TernarySextic.TernarySexticProof.Certificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- Affine apolar interpolation data.  The algebra homomorphism `rho`
typically comes from a finite affine quotient; the graded/projective-safe
variant is defined separately in `ProjectivePresentation`. -/
structure ApolarInterpolationPresentation
    (B : DotForm) (p : Poly) (u : RankFiveVec) where
  R : Type
  [commRingR : CommRing R]
  [algebraR : Algebra ℝ R]
  rho : Poly →ₐ[ℝ] R
  tau : R →ₗ[ℝ] ℝ
  pairing : ∀ f g : Poly, IsCubic f → IsCubic g →
    B (f * g) (residual p u) = tau (rho f * rho g)
  c : Fin 5 → R
  zInv : R
  zInv_mul_sum_sq : zInv * (∑ i : Fin 5, (c i) ^ 2) = 1
  interpolate : ∀ a : R,
    ∃ v : RankFiveVec, ∃ _hv : IsAdmissibleDirection v,
      A u v = 0 ∧ ∀ i : Fin 5, rho (v i) = c i * a

attribute [instance]
  ApolarInterpolationPresentation.commRingR
  ApolarInterpolationPresentation.algebraR

namespace ApolarInterpolationPresentation

variable {B : DotForm} {p : Poly} {u : RankFiveVec}
    (P : ApolarInterpolationPresentation B p u)

def z : P.R := ∑ i : Fin 5, (P.c i) ^ 2

@[simp] theorem zInv_mul_z : P.zInv * P.z = 1 :=
  P.zInv_mul_sum_sq

private theorem tau_sigma_eq
    (v : RankFiveVec) (hv : IsAdmissibleDirection v)
    (a : P.R) (hrho : ∀ i : Fin 5, P.rho (v i) = P.c i * a) :
    B (sigma v) (residual p u) = P.tau (P.z * a ^ 2) := by
  calc
    B (sigma v) (residual p u) =
        ∑ i : Fin 5, B ((v i) ^ 2) (residual p u) := by
      simp [sigma]
    _ = ∑ i : Fin 5, P.tau (P.rho (v i) * P.rho (v i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      simpa [pow_two] using P.pairing (v i) (v i) (hv i) (hv i)
    _ = ∑ i : Fin 5, P.tau ((P.c i * a) * (P.c i * a)) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      rw [hrho]
    _ = P.tau (∑ i : Fin 5, (P.c i * a) * (P.c i * a)) := by
      simp
    _ = P.tau (P.z * a ^ 2) := by
      congr 1
      simp only [z, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _hi
      ring

theorem weighted_square_nonnegative
    (hsocp : IsSOCP B p u) (a : P.R) :
    0 ≤ P.tau (P.z * a ^ 2) := by
  obtain ⟨v, hv, hA, hrho⟩ := P.interpolate a
  have hhess : 0 ≤ hessianTerm B p u v := hsocp.2 v hv
  have hsigma : 0 ≤ B (sigma v) (residual p u) := by
    simpa [hessianTerm, hA] using hhess
  rwa [P.tau_sigma_eq v hv a hrho] at hsigma

private theorem inverse_sos_identity (a : P.R) :
    (∑ i : Fin 5, P.z * (P.zInv * P.c i * a) ^ 2) = a ^ 2 := by
  calc
    (∑ i : Fin 5, P.z * (P.zInv * P.c i * a) ^ 2) =
        (P.z * P.zInv ^ 2 * a ^ 2) *
          (∑ i : Fin 5, (P.c i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _hi
      ring
    _ = (P.zInv * P.z) ^ 2 * a ^ 2 := by
      simp only [z]
      ring
    _ = a ^ 2 := by simp

theorem square_nonnegative
    (hsocp : IsSOCP B p u) (a : P.R) :
    0 ≤ P.tau (a ^ 2) := by
  rw [← P.inverse_sos_identity a]
  simp only [map_sum]
  exact Finset.sum_nonneg fun i _hi ↦
    P.weighted_square_nonnegative hsocp (P.zInv * P.c i * a)

/-- The affine interpolation presentation makes every cubic square
nonnegative under the residual functional. -/
theorem residualCatalecticantNonnegative
    (P : ApolarInterpolationPresentation B p u)
    (hsocp : IsSOCP B p u) (q : Poly) (hq : IsCubic q) :
    0 ≤ B (q ^ 2) (residual p u) := by
  calc
    0 ≤ P.tau ((P.rho q) ^ 2) := P.square_nonnegative hsocp (P.rho q)
    _ = B (q ^ 2) (residual p u) := by
      simpa [pow_two] using (P.pairing q q hq hq).symm

end ApolarInterpolationPresentation

end TernarySextic
