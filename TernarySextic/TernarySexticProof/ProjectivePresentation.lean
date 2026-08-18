import TernarySextic.TernarySexticProof.Apolar
import TernarySextic.TernarySexticProof.Certificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- Regard an admissible direction coordinate as a degree-tagged cubic. -/
def directionCubic (v : RankFiveVec) (hv : IsAdmissibleDirection v)
    (i : Fin 5) : Form 3 :=
  ⟨v i, hv i⟩

@[simp] theorem directionCubic_val
    (v : RankFiveVec) (hv : IsAdmissibleDirection v) (i : Fin 5) :
    (directionCubic v hv i).1 = v i := rfl

/-- Projectively safe apolar interpolation data.  Only the degree-three
piece is trivialized, so no affine chart can discard support at infinity. -/
structure GradedApolarInterpolationPresentation
    (B : DotForm) (p : Poly) (u : RankFiveVec) where
  R : Type
  [commRingR : CommRing R]
  [algebraR : Algebra ℝ R]
  rho₃ : Form 3 →ₗ[ℝ] R
  tau : R →ₗ[ℝ] ℝ
  pairing : ∀ f g : Form 3,
    B (formMul f g).1 (residual p u) = tau (rho₃ f * rho₃ g)
  c : Fin 5 → R
  zInv : R
  zInv_mul_sum_sq : zInv * (∑ i : Fin 5, (c i) ^ 2) = 1
  interpolate : ∀ a : R,
    ∃ v : RankFiveVec, ∃ hv : IsAdmissibleDirection v,
      A u v = 0 ∧
        ∀ i : Fin 5, rho₃ (directionCubic v hv i) = c i * a

attribute [instance]
  GradedApolarInterpolationPresentation.commRingR
  GradedApolarInterpolationPresentation.algebraR

namespace GradedApolarInterpolationPresentation

variable {B : DotForm} {p : Poly} {u : RankFiveVec}
    (P : GradedApolarInterpolationPresentation B p u)

/-- The sum-of-squares weight furnished by the five interpolated
coefficients. -/
def z : P.R := ∑ i : Fin 5, (P.c i) ^ 2

@[simp] theorem zInv_mul_z : P.zInv * P.z = 1 := by
  exact P.zInv_mul_sum_sq

private theorem tau_sigma_eq
    (v : RankFiveVec) (hv : IsAdmissibleDirection v)
    (a : P.R)
    (hrho : ∀ i : Fin 5,
      P.rho₃ (directionCubic v hv i) = P.c i * a) :
    B (sigma v) (residual p u) = P.tau (P.z * a ^ 2) := by
  calc
    B (sigma v) (residual p u) =
        ∑ i : Fin 5, B ((v i) ^ 2) (residual p u) := by
      simp [sigma]
    _ = ∑ i : Fin 5,
        P.tau (P.rho₃ (directionCubic v hv i) *
          P.rho₃ (directionCubic v hv i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      simpa [pow_two] using P.pairing
        (directionCubic v hv i) (directionCubic v hv i)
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

/-- SOCP makes every square nonnegative after multiplication by the unit
SOS weight `z`. -/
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

/-- The unit SOS identity removes the weight, so the presentation functional
is nonnegative on every square. -/
theorem square_nonnegative
    (hsocp : IsSOCP B p u) (a : P.R) :
    0 ≤ P.tau (a ^ 2) := by
  rw [← P.inverse_sos_identity a]
  simp only [map_sum]
  exact Finset.sum_nonneg fun i _hi ↦
    P.weighted_square_nonnegative hsocp (P.zInv * P.c i * a)

/-- A projectively safe interpolation presentation forces the residual
middle catalecticant to be positive semidefinite. -/
theorem residualCatalecticantNonnegative
    (P : GradedApolarInterpolationPresentation B p u)
    (hsocp : IsSOCP B p u) (q : Form 3) :
    0 ≤ B (q.1 ^ 2) (residual p u) := by
  calc
    0 ≤ P.tau ((P.rho₃ q) ^ 2) := P.square_nonnegative hsocp (P.rho₃ q)
    _ = B (q.1 ^ 2) (residual p u) := by
      simpa [formMul, pow_two] using (P.pairing q q).symm

end GradedApolarInterpolationPresentation

end TernarySextic
