import TernarySextic.TernarySexticProof.BinaryFlat22SaturatedMinorUniversal
import TernarySextic.TernarySexticProof.BinaryFlat33SaturatedMinorUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Local saturated-minor residue endpoints

The previous files make every divided three-column relation an honest member
of the universal cubic-syzygy module.  Consequently the only remaining local
input is polynomial: at each maximal residue, choose a common factor of all
pair coefficients such that one maximally divided pair coefficient is
nonzero in that residue.

This file packages exactly that input and proves that it implies the actual
nonisotropic universal-residue criterion.  In particular, neither the false
pointwise-kernel base-change assertion nor a separate universal-realization
hypothesis remains. -/

/-- The three columns complementary to a distinguished pair. -/
private def saturatedEndpointTail : Fin 3 → Fin 5 := ![2, 3, 4]

/-- At every flat `(2,2)` residue, the quadratic-linear pair coefficients
have a common-factor cancellation leaving one visible divided quadratic
pair coefficient. -/
def HasLocallyVisibleSaturatedFlat22Minors
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 2,
      ∃ sigma : Fin 5 ≃ Fin 5,
        h ≠ 0 ∧
          (∀ i j : Fin 5,
            (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1) ∧
          maximalResidueDividedQuadraticPairs D m
            (sigma 0) (sigma 1) ≠ 0

/-- At every flat `(3,3)` residue, cancelling a common factor from the
quadratic-scalar pair coefficients leaves one visible divided linear pair
coefficient. -/
def HasLocallyVisibleSaturatedFlat33Minors
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 1,
      ∃ sigma : Fin 5 ≃ Fin 5,
        h ≠ 0 ∧
          (∀ i j : Fin 5,
            (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1) ∧
          maximalResidueDividedLinearPairs D m
            (sigma 0) (sigma 1) ≠ 0

/-- Every maximal residue of a finite flat operator algebra has
characteristic different from two. -/
theorem two_ne_zero_flatOperatorMaximalResidue
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    (2 : FlatOperatorAlgebra hflat ⧸ m.asIdeal) ≠ 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  intro hzero
  change flatMaximalResidueQuotientMk hflat m
    (2 : FlatOperatorAlgebra hflat) =
      flatMaximalResidueQuotientMk hflat m 0 at hzero
  have hrel : QuotientAddGroup.leftRel m.asIdeal.toAddSubgroup
      (2 : FlatOperatorAlgebra hflat) 0 :=
    Quotient.exact' hzero
  have hneg : -(2 : FlatOperatorAlgebra hflat) ∈ m.asIdeal := by
    simpa using QuotientAddGroup.leftRel_apply.mp hrel
  have hmem : (2 : FlatOperatorAlgebra hflat) ∈ m.asIdeal :=
    m.asIdeal.neg_mem_iff.mp hneg
  have hunitReal : IsUnit (2 : ℝ) := by norm_num
  have hunit : IsUnit (2 : FlatOperatorAlgebra hflat) := by
    have hmap := hunitReal.map
      (algebraMap ℝ (FlatOperatorAlgebra hflat))
    exact (map_ofNat (algebraMap ℝ (FlatOperatorAlgebra hflat)) 2) ▸ hmap
  exact m.isMaximal.ne_top
    (m.asIdeal.eq_top_of_isUnit_mem hmem hunit)

/-- Locally visible saturated quadratic-linear minors give a nonisotropic
universal residue vector in the flat `(2,2)` branch. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_saturatedFlat22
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
    (hvisible : HasLocallyVisibleSaturatedFlat22Minors
      (hflat := hflat) a b) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues huAdm ell hflat := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have htwo : (2 : FlatOperatorAlgebra hflat ⧸ m.asIdeal) ≠ 0 :=
    two_ne_zero_flatOperatorMaximalResidue m
  obtain ⟨h, D, sigma, hh, hfactor, hentry⟩ := hvisible m
  let W := residueSpanOfSubmodule
    (universalFlatCubicSyzygySubmodule hflat u huAdm) m
  have hmem : ∀ r : Fin 3,
      threeColumnPairRelation
          (maximalResidueDividedQuadraticPairs D m)
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r)) ∈ W := by
    intro r
    have h02 : sigma 0 ≠ sigma (saturatedEndpointTail r) := by
      intro heq
      have := sigma.injective heq
      fin_cases r <;> simp [saturatedEndpointTail] at this
    have h12 : sigma 1 ≠ sigma (saturatedEndpointTail r) := by
      intro heq
      have := sigma.injective heq
      fin_cases r <;> simp [saturatedEndpointTail] at this
    let cvec := flatRhoThreeVector hflat
      (restoreQuadraticCoefficientVector ell
        (threeColumnPairRelation D (sigma 0) (sigma 1)
          (sigma (saturatedEndpointTail r))))
    have hc : cvec ∈ universalFlatCubicSyzygySubmodule hflat u huAdm :=
      flatRhoThreeVector_restored_dividedQuadraticLinearMinor_mem_universal
        huAdm hflat h1 h2 e q a b hu D h hh hfactor
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r))
    have hresidue : maximalResidueVector m cvec =
        threeColumnPairRelation
          (maximalResidueDividedQuadraticPairs D m)
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r)) :=
      maximalResidueVector_restoredQuadratic_threeColumnPairRelation
        D m (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r))
          (sigma.injective.ne (by decide)) h02 h12
    apply Submodule.subset_span
    refine ⟨⟨cvec, hc⟩, ?_⟩
    exact hresidue
  have hWdim : 3 ≤ Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) W :=
    three_le_finrank_of_threeColumnPairRelations_mem
      (maximalResidueDividedQuadraticPairs D m) sigma hentry W hmem
  exact exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    htwo W hWdim

/-- Locally visible saturated quadratic-scalar minors give a nonisotropic
universal residue vector in the flat `(3,3)` branch. -/
theorem hasNonisotropicUniversalFlatCubicSyzygyResidues_of_saturatedFlat33
    {B : DotForm} {p : Poly} {u : RankFiveVec} {ell : Form 1}
    (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : ∀ t : Fin 5,
      (admissiblePointCubics u huAdm) t =
        formMul e (a t) + c t • g)
    (hvisible : HasLocallyVisibleSaturatedFlat33Minors
      (hflat := hflat) a c) :
    HasNonisotropicUniversalFlatCubicSyzygyResidues huAdm ell hflat := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have htwo : (2 : FlatOperatorAlgebra hflat ⧸ m.asIdeal) ≠ 0 :=
    two_ne_zero_flatOperatorMaximalResidue m
  obtain ⟨h, D, sigma, hh, hfactor, hentry⟩ := hvisible m
  let W := residueSpanOfSubmodule
    (universalFlatCubicSyzygySubmodule hflat u huAdm) m
  have hmem : ∀ r : Fin 3,
      threeColumnPairRelation
          (maximalResidueDividedLinearPairs D m)
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r)) ∈ W := by
    intro r
    have h02 : sigma 0 ≠ sigma (saturatedEndpointTail r) := by
      intro heq
      have := sigma.injective heq
      fin_cases r <;> simp [saturatedEndpointTail] at this
    have h12 : sigma 1 ≠ sigma (saturatedEndpointTail r) := by
      intro heq
      have := sigma.injective heq
      fin_cases r <;> simp [saturatedEndpointTail] at this
    let cvec := flatRhoThreeVector hflat
      (restoreLinearCoefficientVector ell
        (threeColumnPairRelation D (sigma 0) (sigma 1)
          (sigma (saturatedEndpointTail r))))
    have hc : cvec ∈ universalFlatCubicSyzygySubmodule hflat u huAdm :=
      flatRhoThreeVector_restored_dividedQuadraticScalarMinor_mem_universal
        huAdm hflat e g a c hu D h hh hfactor
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r))
    have hresidue : maximalResidueVector m cvec =
        threeColumnPairRelation
          (maximalResidueDividedLinearPairs D m)
          (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r)) :=
      maximalResidueVector_restoredLinear_threeColumnPairRelation
        D m (sigma 0) (sigma 1) (sigma (saturatedEndpointTail r))
          (sigma.injective.ne (by decide)) h02 h12
    apply Submodule.subset_span
    refine ⟨⟨cvec, hc⟩, ?_⟩
    exact hresidue
  have hWdim : 3 ≤ Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) W :=
    three_le_finrank_of_threeColumnPairRelations_mem
      (maximalResidueDividedLinearPairs D m) sigma hentry W hmem
  exact exists_mem_sum_sq_ne_zero_of_finrank_ge_three_of_two_ne_zero
    htwo W hWdim

end TernarySextic
