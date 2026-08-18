import TernarySextic.TernarySexticProof.FlatApolarAlgebra
import TernarySextic.TernarySexticProof.ProjectivePresentation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-- The remaining interpolation data after a flat Lefschetz form has
constructed the finite apolar algebra.  The five coefficients have a unit
sum of squares, and every algebra multiple lifts to an exact polynomial
syzygy of the five factor cubics. -/
structure FlatSyzygyInterpolationData
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) where
  c : Fin 5 → FlatOperatorAlgebra hflat
  zInv : FlatOperatorAlgebra hflat
  zInv_mul_sum_sq : zInv * (∑ i : Fin 5, (c i) ^ 2) = 1
  interpolate : ∀ a : FlatOperatorAlgebra hflat,
    ∃ v : RankFiveVec, ∃ hv : IsAdmissibleDirection v,
      A u v = 0 ∧
        ∀ i : Fin 5,
          flatRhoThree hflat (directionCubic v hv i) = c i * a

/-- Flat apolar algebra plus a unit-SOS syzygy interpolation section gives
the projectively safe presentation used by the analytic SOCP argument. -/
def FlatSyzygyInterpolationData.toGradedApolarInterpolationPresentation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1}
    {hflat : IsFlatLefschetzForm (residualFunctional B p u) ell}
    (D : FlatSyzygyInterpolationData B p u ell hflat) :
    GradedApolarInterpolationPresentation B p u where
  R := FlatOperatorAlgebra hflat
  commRingR := instCommRingFlatOperatorAlgebra hflat
  algebraR := instAlgebraFlatOperatorAlgebra hflat
  rho₃ := flatRhoThree hflat
  tau := flatOperatorTau hflat
  pairing := by
    intro f g
    exact (flatOperatorTau_rhoThree_mul hflat f g).symm
  c := D.c
  zInv := D.zInv
  zInv_mul_sum_sq := D.zInv_mul_sum_sq
  interpolate := D.interpolate

theorem FlatSyzygyInterpolationData.residualCatalecticantNonnegative
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1}
    {hflat : IsFlatLefschetzForm (residualFunctional B p u) ell}
    (D : FlatSyzygyInterpolationData B p u ell hflat)
    (hsocp : IsSOCP B p u) (q : Form 3) :
    0 ≤ B (q.1 ^ 2) (residual p u) :=
  D.toGradedApolarInterpolationPresentation.residualCatalecticantNonnegative
    hsocp q

end TernarySextic
