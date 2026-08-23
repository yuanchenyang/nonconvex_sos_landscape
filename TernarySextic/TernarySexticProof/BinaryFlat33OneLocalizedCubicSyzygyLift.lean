import TernarySextic.TernarySexticProof.BinaryFlat33PrincipalMinorGeneration
import TernarySextic.TernarySexticProof.EssentialFlat33OneLocalizedCubicSyzygyLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! # Blueprint-faithful local lifting in binary flat `(3,3)`

The scalar-pivot degree-five correction condition is stronger than the
local statement used by Lemma 3.2 of the blueprint and can have a genuine
colon/Tor obstruction.  The endpoint needed by the Hessian argument is
instead one visible cubic-coefficient syzygy at each local component,
together with exact lifts of its products by a basis of the length-three
flat algebra.

This file gives that endpoint a binary-specific name and records useful
sufficient conditions already supplied by the complete-intersection
cofactor argument.  In particular, it does not assert the generally false
vanishing of the whole pivot correction cokernel.
-/

/-- Binary fixed-basis form of the one-local cubic lifting statement.  The
three displayed products are exactly the finite amount of degree-three
regularity used to make the chosen visible class universal. -/
def HasBinaryFlat33OneLocalCubicFinBasisLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      maximalResidueVector m c ≠ 0 ∧
      ∀ j : Fin 3,
        ∃ f : Fin 5 → Form 3,
          f ∈ LinearMap.ker
              (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
          flatRhoThreeVector hflat f = fun i ↦
            flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * c i

/-- The binary predicate is definitionally the same faithful fixed-basis
endpoint as the general one-local cubic interface. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_iff_general
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 ↔
      HasEssentialFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  rfl

/-- The binary fixed-basis statement is exactly nonvanishing of the honest
universal cubic-syzygy residue at every local component. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 ↔
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  exact essentialFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
    hu ell hflat h2

/-- Honest realization of the two principal cofactor-kernel families is a
concrete sufficient condition for the binary one-local cubic lifts. -/
theorem hasBinaryFlat33OneLocalCubicFinBasisLifts_of_principalKernelRealization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hprincipal : Flat33RequiredPrincipalKernelIsHonestlyRealized
      hu ell hflat a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  rw [binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues]
  exact hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat33_principalKernel
    hB hu hsocp ell hflat a c hprincipal

/-- Realization of the whole cofactor kernel implies the faithful binary
one-local statement, while avoiding any assertion about the larger pivot
Tor quotient. -/
theorem hasBinaryFlat33OneLocalCubicFinBasisLifts_of_cofactorKernelRealization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hfull : Flat33CofactorKernelIsHonestlyRealized hu ell hflat a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  apply hasBinaryFlat33OneLocalCubicFinBasisLifts_of_principalKernelRealization
    hB hu hsocp ell hflat h2 a c
  exact flat33RequiredPrincipalKernelIsHonestlyRealized_of_full
    hu ell hflat a c hfull

/-- The canonical linear multiples of the quadratic--scalar Pluecker
minors give an entirely polynomial sufficient condition for the local
cubic lifts.  This is the useful Hilbert--Burch/minor route when the
principal vectors can be isolated globally. -/
theorem hasBinaryFlat33OneLocalCubicFinBasisLifts_of_requiredMinorGeneration
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (hgeneration :
      Flat33RequiredPrincipalKernelIsGeneratedByExactLinearMinors
        (hflat := hflat) a c) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  apply hasBinaryFlat33OneLocalCubicFinBasisLifts_of_principalKernelRealization
    hB hu hsocp ell hflat h2 a c
  exact flat33RequiredPrincipalKernelIsHonestlyRealized_of_requiredMinorGeneration
    hu ell hflat e g a c hdecomp hgeneration

end TernarySextic
