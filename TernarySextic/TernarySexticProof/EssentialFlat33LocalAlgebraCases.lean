import TernarySextic.TernarySexticProof.EssentialFlat33LocalAlgebraDichotomy
import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroLocalCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/- These local aliases make the deliberately custom flat-algebra scalar
structure visible while elaborating ideal-subtype statements in this file. -/
local instance instModuleFlatOperatorAlgebraLocal
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L} :
    Module ℝ (FlatOperatorAlgebra hflat) :=
  instModuleFlatOperatorAlgebra hflat

local instance instAlgebraFlatOperatorAlgebraLocal
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L} :
    Algebra ℝ (FlatOperatorAlgebra hflat) :=
  instAlgebraFlatOperatorAlgebra hflat

/-! # Local algebra cases for the essential `(3,3)` flat algebra

This specializes the intrinsic two-dimensional submodule dichotomy to a real
maximal component of the three-dimensional flat operator algebra.  Nilpotence
of order three remains an explicit premise: it is the precise local Artinian
input still to be extracted from the presentation/classification layer.
-/

/-- Exhaustive fat/curvilinear split at a real length-three component.
The curvilinear alternative includes a canonical nonzero socle generator
`t^2` and a basis `t,t^2` of the maximal ideal. -/
theorem essentialFlat33_realMaximalIdeal_squareZero_or_curvilinear
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hcube : ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
      ∀ z ∈ m.asIdeal, (x * y) * z = 0) :
    (∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal, x * y = 0) ∨
      ∃ (t : FlatOperatorAlgebra hflat) (_ht : t ∈ m.asIdeal),
        t ^ 2 ≠ 0 ∧
        (∀ z ∈ m.asIdeal, (t ^ 2) * z = 0) ∧
        ∃ b : Module.Basis (Fin 2) ℝ (maximalIdealRealSubmodule m),
          (b 0 : FlatOperatorAlgebra hflat) = t ∧
          (b 1 : FlatOperatorAlgebra hflat) = t ^ 2 := by
  letI : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  let W := maximalIdealRealSubmodule m
  have hsmulMul : ∀ (a : ℝ) (x y : FlatOperatorAlgebra hflat),
      (a • x) * y = a • (x * y) := by
    intro a x y
    change algebraMap ℝ (FlatOperatorAlgebra hflat) a * x * y =
      algebraMap ℝ (FlatOperatorAlgebra hflat) a * (x * y)
    exact mul_assoc _ _ _
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    exact m.asIdeal.mul_mem_left x hy
  have hcubeW : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      (x * y) * z = 0 := hcube
  exact
    submodule_squareZero_or_curvilinear_basis_of_finrank_two_cube_zero
      (R := FlatOperatorAlgebra hflat) (W := W)
      (hfin := finrank_maximalIdealRealSubmodule_eq_two_of_flat33_real
        hflat h2 m hreal)
      (hsmulMul := hsmulMul) (hmul := hmul) hcubeW

end TernarySextic
