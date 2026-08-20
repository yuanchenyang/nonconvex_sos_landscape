import TernarySextic.TernarySexticProof.BinaryFlatRangeFiberUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Honest range-fiber targets for the binary complete intersections

The flat `(2,2)` and `(3,3)` decompositions each provide two cofactor rows.
Their reductions have a pointwise kernel of dimension at least three, but
that pointwise fact alone is not enough: those relations must survive the
range-fiber obstruction for the canonical quotient by the universal cubic
syzygy module.  The two predicates below are exactly that remaining local
calculation, specialized to the already-defined complete-intersection rows.
-/

/-- Honest range-fiber exactness for the quadratic-linear cofactor rows of
the binary flat `(2,2)` complete intersection. -/
def HasUniversalFlat22CofactorRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  HasUniversalFlatCubicTwoRowRangeFiberExactness hu hflat
    (fun m ↦ maximalResidueFlat22CofactorMatrix a b m)

/-- Honest range-fiber exactness for the quadratic-scalar cofactor rows of
the binary flat `(3,3)` complete intersection. -/
def HasUniversalFlat33CofactorRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  HasUniversalFlatCubicTwoRowRangeFiberExactness hu hflat
    (fun m ↦ maximalResidueFlat33CofactorMatrix a c m)

/-- Honest range-fiber exactness of the explicit `(2,2)` rows produces the
complete flat interpolation datum. -/
def flatSyzygyInterpolationData_of_flat22CofactorRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hfiber : HasUniversalFlat22CofactorRangeFiberExactness
      hu hflat a b) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_rangeFiberExactness hu hflat
    (fun m ↦ maximalResidueFlat22CofactorMatrix a b m) hfiber

/-- Honest range-fiber exactness of the explicit `(3,3)` rows produces the
complete flat interpolation datum. -/
def flatSyzygyInterpolationData_of_flat33CofactorRangeFiberExactness
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hfiber : HasUniversalFlat33CofactorRangeFiberExactness
      hu hflat a c) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_rangeFiberExactness hu hflat
    (fun m ↦ maximalResidueFlat33CofactorMatrix a c m) hfiber

end TernarySextic
