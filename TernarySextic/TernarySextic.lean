import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-
`TernarySextic/TernarySextic.lean` is the immutable statement file for the
rank-five ternary-sextic formalization.  Proof development belongs in
`TernarySextic/TernarySexticProof/`, with the final declaration in
`TernarySextic/TernarySexticProof.lean`.
-/

/-- We use one affine chart: homogeneous ternary sextics become polynomials
of total degree at most six in two variables. -/
abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- A rank-five Burer--Monteiro factor is a five-tuple of cubic forms. -/
abbrev RankFiveVec := Fin 5 → Poly

/-- Degree bound for a dehomogenized ternary cubic. -/
def IsCubic (p : Poly) : Prop :=
  p.totalDegree ≤ 3

/-- Degree bound for a dehomogenized ternary sextic. -/
def IsSextic (p : Poly) : Prop :=
  p.totalDegree ≤ 6

/-- Admissible factor variables: every coordinate is a cubic. -/
def IsAdmissiblePoint (u : RankFiveVec) : Prop :=
  ∀ i, IsCubic (u i)

/-- Tangent directions obey the same cubic degree bound. -/
def IsAdmissibleDirection (v : RankFiveVec) : Prop :=
  IsAdmissiblePoint v

/-- The quadratic factorization map `σ(u) = ∑ i, uᵢ²`. -/
def sigma (u : RankFiveVec) : Poly :=
  ∑ i : Fin 5, (u i) ^ 2

/-- The linearization `Aᵤ(v) = ∑ i, uᵢvᵢ`. -/
def A (u v : RankFiveVec) : Poly :=
  ∑ i : Fin 5, u i * v i

/-- The residual of a factor tuple from the target sextic. -/
def residual (p : Poly) (u : RankFiveVec) : Poly :=
  sigma u - p

/-- SOS feasibility for the target: a sextic with a finite cubic-square
decomposition. -/
def IsSOSSextic (p : Poly) : Prop :=
  IsSextic p ∧
    ∃ k : ℕ, ∃ qs : Fin k → Poly,
      (∀ i, IsCubic (qs i)) ∧ p = ∑ i : Fin k, (qs i) ^ 2

/-- The development is abstract over the bilinear form defining the penalty
objective. -/
abbrev DotForm := LinearMap.BilinForm ℝ Poly

/-- Positive definiteness of the objective bilinear form. -/
def IsPositiveDefinite (B : DotForm) : Prop :=
  B.toQuadraticMap.PosDef

/-- The quadratic penalty objective. -/
def objective (B : DotForm) (p : Poly) (u : RankFiveVec) : ℝ :=
  B (residual p u) (residual p u)

/-- First-order criticality along all admissible cubic directions. -/
def IsFOCP (B : DotForm) (p : Poly) (u : RankFiveVec) : Prop :=
  ∀ v : RankFiveVec,
    IsAdmissibleDirection v → B (A u v) (residual p u) = 0

/-- The Hessian quadratic form along an admissible direction. -/
def hessianTerm
    (B : DotForm) (p : Poly) (u v : RankFiveVec) : ℝ :=
  B (sigma v) (residual p u) + 2 * B (A u v) (A u v)

/-- Second-order criticality for the rank-five ternary-sextic problem. -/
def IsSOCP (B : DotForm) (p : Poly) (u : RankFiveVec) : Prop :=
  IsFOCP B p u ∧
    ∀ v : RankFiveVec,
      IsAdmissibleDirection v → 0 ≤ hessianTerm B p u v

/-- Fixed target statement for the ternary-sextic proof track. -/
def TernarySexticRankFiveNoSpuriousSOCP : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    residual p u = 0

end TernarySextic
