import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedMinorSyzygies
import TernarySextic.TernarySexticProof.EssentialFlat33RhoOneEquiv

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Finite universal endpoint for augmented essential `(3,3)` minors -/

/-- A visible augmented minor at every maximal residue, together with honest
restoration of its three standard linear multiples, supplies nonzero honest
universal residues.  This is the fully concrete finite endpoint for the
rank-three locus where the augmented cofactor matrix has residue rank three. -/
theorem hasNonzeroUniversalResidues_of_augmentedMinors_standardLinearLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hlocal : ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
      ∃ (t : Fin 5) (x y z : Fin 7),
        factorColumnEmbedding t ≠ x ∧
        factorColumnEmbedding t ≠ y ∧
        factorColumnEmbedding t ≠ z ∧
        flatMaximalResidueQuotientMk hflat m
          (flatRhoThree hflat
            (linearColumnDet3
              (essentialFlat33AugmentedColumns a s x)
              (essentialFlat33AugmentedColumns a s y)
              (essentialFlat33AugmentedColumns a s z))) ≠ 0 ∧
        ∀ j : Fin 3,
          (fun i ↦
            flatRhoOne hflat (taggedStandardLinearBasis j) *
              flatRhoThreeVector hflat
                (essentialFlat33AugmentedCofactorRelation a s
                  (factorColumnEmbedding t) x y z) i) ∈
            flatCubicSyzygyClassSpace hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply
    hasNonzeroUniversalFlatCubicSyzygyResidues_of_standardLinear_mul_classes
      hu ell hflat h1 h2
  intro m
  obtain ⟨t, x, y, z, htx, hty, htz, hminor, hlift⟩ := hlocal m
  let c : Fin 5 → FlatOperatorAlgebra hflat :=
    flatRhoThreeVector hflat
      (essentialFlat33AugmentedCofactorRelation a s
        (factorColumnEmbedding t) x y z)
  refine ⟨c, ?_, ?_⟩
  · exact
      maximalResidueVector_flatRhoThreeVector_augmentedCofactor_ne_zero
        hflat a s m t x y z htx hty htz hminor
  · intro j
    exact hlift j

end TernarySextic
