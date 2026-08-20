import TernarySextic.TernarySexticProof.FlatApolarAlgebra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Spectrum.Maximal.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- The inherited ambient endomorphism action on `FlatOperatorAlgebra`
prevents Lean from selecting the usual self-module instance automatically. -/
instance instModuleSelfFlatOperatorAlgebraInterpolation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Module (FlatOperatorAlgebra hflat) (FlatOperatorAlgebra hflat) :=
  Semiring.toModule

end TernarySextic
