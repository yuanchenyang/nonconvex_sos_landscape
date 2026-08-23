import TernarySextic.TernarySexticProof.BinaryFlatSaturatedGlobalChart
import TernarySextic.TernarySexticProof.HessianNullUniversalResidues

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Faithful nonzero-residue endpoints for binary `(3,3)` minors

The saturated-minor construction predates the Hessian strictness theorem and
therefore proves the stronger, purely algebraic nonisotropy condition.  The
rank-three assembly now only asks that every maximal residue contain a
nonzero honest universal class.  This file records the exact conversion,
weakens the raw-minor chart to one visible universal relation per residue, and
packages the complete common-factor/saturated branch at that boundary.
-/

/-- In the unsaturated quadratic-minor chart, the faithful local target is
only one visible three-column minor which is honestly universal.  This is
strictly weaker than `Flat33MinorSyzygiesAreUniversal` together with local
rank two: neither all minors nor three independent residue relations are
required after Hessian strictness. -/
def HasLocallyVisibleUniversalFlat33Minor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      flatRhoThreeVector hflat
          (linearTimesQuadraticVector ell
            (quadraticScalarMinorSyzygy a c i j k)) ∈
        universalFlatCubicSyzygySubmodule hflat u hu ∧
      threeColumnMinorRelation
          (maximalResidueFlat33CofactorMatrix a c m) i j k ≠ 0

/-- One visible honestly universal raw `(3,3)` minor at every maximal ideal
already supplies the faithful nonzero-residue endpoint. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_visibleFlat33Minor
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hvisible : HasLocallyVisibleUniversalFlat33Minor
      hu ell hflat a c) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨i, j, k, hij, hik, hjk, hc, hminor⟩ := hvisible m
  let d := flatRhoThreeVector hflat
    (linearTimesQuadraticVector ell
      (quadraticScalarMinorSyzygy a c i j k))
  let dbar := threeColumnMinorRelation
    (maximalResidueFlat33CofactorMatrix a c m) i j k
  refine ⟨dbar, ?_, hminor⟩
  apply Submodule.subset_span
  refine ⟨⟨d, hc⟩, ?_⟩
  exact maximalResidueVector_quadraticScalarMinor_eq
    a c m i j k hij hik hjk

/-- The former rank-two/all-minors hypotheses imply the faithful one-visible
minor hypothesis.  This records that the new endpoint is a genuine weakening
of `hasNonisotropicUniversalFlatCubicSyzygyResidues_of_flat33_minors`. -/
theorem hasLocallyVisibleUniversalFlat33Minor_of_regular
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hregular : HasLocallyRegularFlat33CofactorRows
      (hflat := hflat) a c)
    (huniversal : Flat33MinorSyzygiesAreUniversal
      hu ell hflat a c) :
    HasLocallyVisibleUniversalFlat33Minor hu ell hflat a c := by
  intro m
  obtain ⟨sigma, hsigma⟩ := hregular m
  have h02 : sigma 0 ≠ sigma 2 := sigma.injective.ne (by decide)
  have h12 : sigma 1 ≠ sigma 2 := sigma.injective.ne (by decide)
  refine ⟨sigma 0, sigma 1, sigma 2,
    sigma.injective.ne (by decide), h02, h12, ?_, ?_⟩
  · exact huniversal (sigma 0) (sigma 1) (sigma 2)
      (sigma.injective.ne (by decide)) h02 h12
  · intro hzero
    have hcoord := congrFun hzero (sigma 2)
    simp [threeColumnMinorRelation] at hcoord
    exact hsigma hcoord

/-- Compatibility wrapper recovering the faithful nonzero conclusion from
the older all-minors/local-rank-two interface. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat33_minors
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hregular : HasLocallyRegularFlat33CofactorRows
      (hflat := hflat) a c)
    (huniversal : Flat33MinorSyzygiesAreUniversal
      hu ell hflat a c) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
  hasNonzeroUniversalFlatCubicSyzygyResidues_of_visibleFlat33Minor
    hu hflat a c
      (hasLocallyVisibleUniversalFlat33Minor_of_regular
        hu hflat a c hregular huniversal)

/-- At a symmetric SOCP, the one-visible-minor condition directly closes the
flat interpolation step.  Hessian strictness upgrades the nonzero residues
constructed above to the required nonisotropic residues. -/
def flatSyzygyInterpolationData_of_visibleFlat33Minor
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hvisible : HasLocallyVisibleUniversalFlat33Minor
      hu ell hflat a c) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues hu ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hB hu hsocp ell hflat
        (hasNonzeroUniversalFlatCubicSyzygyResidues_of_visibleFlat33Minor
          hu hflat a c hvisible))

/-- A nonisotropic universal residue is in particular nonzero. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_nonisotropic
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hnonisotropic : HasNonisotropicUniversalFlatCubicSyzygyResidues
      hu ell hflat) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  obtain ⟨d, hd, hdSq⟩ := hnonisotropic m
  refine ⟨d, hd, ?_⟩
  intro hdZero
  apply hdSq
  subst d
  simp [coefficientSumSq]

/-- Locally visible saturated quadratic-scalar minors give a nonzero honest
universal residue at every maximal ideal in the flat `(3,3)` branch. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_saturatedFlat33
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : ∀ t : Fin 5,
      admissiblePointCubics u huAdm t =
        formMul e (a t) + c t • g)
    (hvisible : HasLocallyVisibleSaturatedFlat33Minors
      (hflat := hflat) a c) :
    HasNonzeroUniversalFlatCubicSyzygyResidues huAdm ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_nonisotropic
    huAdm ell hflat
  exact hasNonisotropicUniversalFlatCubicSyzygyResidues_of_saturatedFlat33
    huAdm hflat e g a c hu hvisible

/-- A single global unimodular saturated-minor chart supplies the faithful
nonzero-residue hypothesis for the binary flat `(3,3)` branch. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_globalSaturatedFlat33
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : ∀ t : Fin 5,
      admissiblePointCubics u huAdm t =
        formMul e (a t) + c t • g)
    (hglobal : HasGloballyUnimodularSaturatedFlat33Minors
      (hflat := hflat) a c) :
    HasNonzeroUniversalFlatCubicSyzygyResidues huAdm ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_saturatedFlat33
    huAdm hflat e g a c hu
  exact hasLocallyVisibleSaturatedFlat33Minors_of_global a c hglobal

end TernarySextic
