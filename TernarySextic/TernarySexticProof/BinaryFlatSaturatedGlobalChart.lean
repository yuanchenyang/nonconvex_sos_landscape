import TernarySextic.TernarySexticProof.BinaryFlatSaturatedResidueEndpoints

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # A global unit-ideal certificate for the saturated binary charts

The local hypotheses in `BinaryFlatSaturatedResidueEndpoints` ask, at every
maximal ideal, for one visible divided pair coefficient.  The polynomial
factor and the divided pair family arising from a maximal common-factor
cancellation are in fact global.  Once their flat classes generate the unit
ideal, visibility at every maximal ideal is automatic.

This file records that elementary passage.  It leaves the genuinely binary
input in its most useful global form: prove that the maximally divided
off-diagonal pair coefficients generate the unit ideal of the flat operator
algebra. -/

/-- A single common-factor cancellation for the flat `(2,2)` minors whose
divided quadratic pair coefficients generate the unit ideal.  Indexing the
generators by permutations records only off-diagonal pairs and matches the
three-column endpoint without a separate permutation-extension lemma. -/
def HasGloballyUnimodularSaturatedFlat22Minors
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 2,
    h ≠ 0 ∧
      (∀ i j : Fin 5,
        (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1) ∧
      Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
        flatRhoTwo hflat (D (sigma 0) (sigma 1))) = ⊤

/-- A single common-factor cancellation for the flat `(3,3)` minors whose
divided linear pair coefficients generate the unit ideal. -/
def HasGloballyUnimodularSaturatedFlat33Minors
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 1,
    h ≠ 0 ∧
      (∀ i j : Fin 5,
        (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1) ∧
      Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
        flatRhoOne hflat (D (sigma 0) (sigma 1))) = ⊤

private theorem exists_quadraticPair_visible_at_maximal_of_span_eq_top
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 2)
    (hspan : Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoTwo hflat (D (sigma 0) (sigma 1))) = ⊤)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ sigma : Equiv.Perm (Fin 5),
      maximalResidueDividedQuadraticPairs D m
        (sigma 0) (sigma 1) ≠ 0 := by
  by_contra hnone
  simp only [not_exists, not_ne_iff] at hnone
  have hle :
      Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
        flatRhoTwo hflat (D (sigma 0) (sigma 1))) ≤ m.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨sigma, rfl⟩
    have hz := hnone sigma
    change Submodule.Quotient.mk
      (flatRhoTwo hflat (D (sigma 0) (sigma 1))) = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  have htop : (⊤ : Ideal (FlatOperatorAlgebra hflat)) ≤ m.asIdeal := by
    rw [← hspan]
    exact hle
  exact m.isMaximal.ne_top (top_unique htop)

private theorem exists_linearPair_visible_at_maximal_of_span_eq_top
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 1)
    (hspan : Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoOne hflat (D (sigma 0) (sigma 1))) = ⊤)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ sigma : Equiv.Perm (Fin 5),
      maximalResidueDividedLinearPairs D m
        (sigma 0) (sigma 1) ≠ 0 := by
  by_contra hnone
  simp only [not_exists, not_ne_iff] at hnone
  have hle :
      Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
        flatRhoOne hflat (D (sigma 0) (sigma 1))) ≤ m.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨sigma, rfl⟩
    have hz := hnone sigma
    change Submodule.Quotient.mk
      (flatRhoOne hflat (D (sigma 0) (sigma 1))) = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  have htop : (⊤ : Ideal (FlatOperatorAlgebra hflat)) ≤ m.asIdeal := by
    rw [← hspan]
    exact hle
  exact m.isMaximal.ne_top (top_unique htop)

/-- A global unit-ideal certificate supplies all local saturated `(2,2)`
charts at once. -/
theorem hasLocallyVisibleSaturatedFlat22Minors_of_global
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hglobal : HasGloballyUnimodularSaturatedFlat22Minors
      (hflat := hflat) a b) :
    HasLocallyVisibleSaturatedFlat22Minors (hflat := hflat) a b := by
  obtain ⟨h, D, hh, hfactor, hspan⟩ := hglobal
  intro m
  obtain ⟨sigma, hsigma⟩ :=
    exists_quadraticPair_visible_at_maximal_of_span_eq_top D hspan m
  exact ⟨h, D, sigma, hh, hfactor, hsigma⟩

/-- A global unit-ideal certificate supplies all local saturated `(3,3)`
charts at once. -/
theorem hasLocallyVisibleSaturatedFlat33Minors_of_global
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hglobal : HasGloballyUnimodularSaturatedFlat33Minors
      (hflat := hflat) a c) :
    HasLocallyVisibleSaturatedFlat33Minors (hflat := hflat) a c := by
  obtain ⟨h, D, hh, hfactor, hspan⟩ := hglobal
  intro m
  obtain ⟨sigma, hsigma⟩ :=
    exists_linearPair_visible_at_maximal_of_span_eq_top D hspan m
  exact ⟨h, D, sigma, hh, hfactor, hsigma⟩

/-- Global saturated `(2,2)` minors directly construct the honest flat
interpolation data. -/
def flatSyzygyInterpolationData_of_globalSaturatedFlat22
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (e : Form 1) (q : Form 2)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hu : ∀ t : Fin 5,
      (admissiblePointCubics u huAdm) t =
        formMul e (a t) + formMul q (b t))
    (hglobal : HasGloballyUnimodularSaturatedFlat22Minors
      (hflat := hflat) a b) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues huAdm ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_saturatedFlat22
      huAdm hflat h1 h2 e q a b hu
        (hasLocallyVisibleSaturatedFlat22Minors_of_global a b hglobal))

/-- Global saturated `(3,3)` minors directly construct the honest flat
interpolation data. -/
def flatSyzygyInterpolationData_of_globalSaturatedFlat33
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : ∀ t : Fin 5,
      (admissiblePointCubics u huAdm) t =
        formMul e (a t) + c t • g)
    (hglobal : HasGloballyUnimodularSaturatedFlat33Minors
      (hflat := hflat) a c) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_universalResidues huAdm ell hflat
    (hasNonisotropicUniversalFlatCubicSyzygyResidues_of_saturatedFlat33
      huAdm hflat e g a c hu
        (hasLocallyVisibleSaturatedFlat33Minors_of_global a c hglobal))

end TernarySextic
