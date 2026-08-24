import TernarySextic.TernarySexticProof.EssentialFlat33RankTwoGcdFreeTransversality
import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroLocalCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! ## The unconditional residue row normal form -/

/-- A three-row matrix of column rank two has a nonzero row covector which
annihilates every column.  This is the coordinate-free form of applying an
invertible row operation so that the last residue row is zero. -/
theorem exists_nonzero_annihilatingRow_of_finThreeRowRelationMap_finrank_two
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K)
    (hrank : Module.finrank K
      (LinearMap.range (finThreeRowRelationMap A)) = 2) :
    ∃ phi : Module.Dual K (Fin 3 → K),
      phi ≠ 0 ∧ ∀ i : Fin n, phi (A i) = 0 := by
  let W : Subspace K (Fin 3 → K) :=
    LinearMap.range (finThreeRowRelationMap A)
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hAnnDim : Module.finrank K W.dualAnnihilator = 1 := by
    have hdim' : 2 + Module.finrank K W.dualAnnihilator = 3 := by
      simpa [W, hrank] using hdim
    omega
  have hAnnNe : W.dualAnnihilator ≠ ⊥ := by
    intro hbot
    rw [hbot] at hAnnDim
    simp at hAnnDim
  obtain ⟨phi, hphiMem, hphiNe⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hAnnNe
  refine ⟨phi, hphiNe, ?_⟩
  intro i
  apply (Submodule.mem_dualAnnihilator phi).mp hphiMem
  change A i ∈ LinearMap.range (finThreeRowRelationMap A)
  rw [range_finThreeRowRelationMap_eq_span_columns]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Applied to the seven essential columns, augmented residue rank two
therefore always admits an annihilating residue row covector.  Notice that
this statement concerns only residues; it does not assert that the chosen
row of the seven degree-one lifts lies on a common real line. -/
theorem exists_nonzero_annihilatingRow_of_essentialFlat33_residueRank_two
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    ∃ phi : Module.Dual (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (Fin 3 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      phi ≠ 0 ∧
      ∀ i : Fin 7,
        phi (essentialFlat33MaximalResidueAugmentedColumns a s m i) = 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 2 at hrank
  exact
    exists_nonzero_annihilatingRow_of_finThreeRowRelationMap_finrank_two
      (essentialFlat33MaximalResidueAugmentedColumns a s m) hrank

/-- At a real residue the annihilating residue row can be chosen with real
coefficients.  Contracting every augmented column with that row produces an
honest linear form in the two-dimensional maximal-linear plane.  This is
the actual row-normalized `3 x 7` first-jet matrix supplied by residue rank
two, before using failure of transverse persistence. -/
theorem exists_real_annihilatingRow_with_transverseEntries_mem_maximalPlane
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    ∃ gamma : Fin 3 → ℝ,
      gamma ≠ 0 ∧
      ∀ i : Fin 7,
        (∑ j : Fin 3, gamma j •
          essentialFlat33AugmentedColumns a s i j) ∈
            essentialFlat33MaximalLinearSubspace hflat m := by
  classical
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  obtain ⟨phi, hphiNe, hphi⟩ :=
    exists_nonzero_annihilatingRow_of_essentialFlat33_residueRank_two
      a s m hrank
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  have hsurj := algebraMap_surjective_of_finrank_eq_one hresidue
  choose gamma hgamma using fun j : Fin 3 ↦
    hsurj (phi (Pi.single j 1))
  have hphiExpand
      (v : Fin 3 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) :
      phi v = ∑ j : Fin 3,
        v j * algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (gamma j) := by
    have hv : v = ∑ j : Fin 3, v j •
        (Pi.single j 1 : Fin 3 →
          FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
      funext k
      fin_cases k <;> simp [Fin.sum_univ_three]
    calc
      phi v = phi (∑ j : Fin 3, v j •
          (Pi.single j 1 : Fin 3 →
            FlatOperatorAlgebra hflat ⧸ m.asIdeal)) := congrArg phi hv
      _ = ∑ j : Fin 3, v j • phi (Pi.single j 1) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        exact map_smul phi (v j) (Pi.single j 1)
      _ = ∑ j : Fin 3,
          v j * algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
            (gamma j) := by
        apply Finset.sum_congr rfl
        intro j _hj
        rw [← hgamma j]
        rfl
  have hgammaNe : gamma ≠ 0 := by
    intro hzero
    apply hphiNe
    apply LinearMap.ext
    intro v
    change phi v = 0
    rw [hphiExpand]
    simp [hzero]
  refine ⟨gamma, hgammaNe, ?_⟩
  intro i
  change flatRhoOne hflat
      (∑ j : Fin 3, gamma j •
        essentialFlat33AugmentedColumns a s i j) ∈ m.asIdeal
  apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp
  change maximalResidueFlatRhoOne m
      (∑ j : Fin 3, gamma j •
        essentialFlat33AugmentedColumns a s i j) = 0
  calc
    maximalResidueFlatRhoOne m
        (∑ j : Fin 3, gamma j •
          essentialFlat33AugmentedColumns a s i j) =
        ∑ j : Fin 3,
          algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) (gamma j) *
            essentialFlat33MaximalResidueAugmentedColumns a s m i j := by
      simp only [maximalResidueFlatRhoOne, map_sum, map_smul,
        essentialFlat33MaximalResidueAugmentedColumns]
      apply Finset.sum_congr rfl
      intro j _hj
      change Submodule.Quotient.mk (p := m.asIdeal)
          ((gamma j : ℝ) • flatOperatorGenerator hflat
            (essentialFlat33AugmentedColumns a s i j) :
              FlatOperatorAlgebra hflat) =
        (Ideal.Quotient.field m.asIdeal).mul
          (algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) (gamma j))
          (Submodule.Quotient.mk (p := m.asIdeal)
            (flatOperatorGenerator hflat
              (essentialFlat33AugmentedColumns a s i j)) :
                FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      rfl
    _ = ∑ j : Fin 3,
          essentialFlat33MaximalResidueAugmentedColumns a s m i j *
            algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
              (gamma j) := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact mul_comm _ _
    _ = phi (essentialFlat33MaximalResidueAugmentedColumns a s m i) :=
      (hphiExpand _).symm
    _ = 0 := hphi i

/-! # The general row-line degeneracy behind rank-two failure

The specific transverse chart `(X,Y,0),(Z,X,Y)` is unnecessarily rigid.
The invariant algebraic feature which forces a common factor is only this:
after choosing one row coordinate, that coordinate of all seven augmented
columns lies in a single nonzero line of `Form 1`.

For the two Hilbert--Burch columns, this makes the two maximal minors away
from the selected row divisible by the line generator.  For each factor
column, its selected entry is divisible as well.  Hence every term in the
Hilbert--Burch factorization of each cubic has that common factor.

This file proves that classification for all three possible selected rows.
The remaining square-zero matrix calculation is exposed in the final
theorem as a concrete implication from failure of cofactor persistence to
the displayed row-line data; no new opaque geometric predicate is added. -/

/-- Coordinate-free row-line classification.  It is enough that one
nonzero real linear combination of the three rows of all seven augmented
columns lies in a common line.  This is precisely what an arbitrary real
`GL₃` row normalization means; no distinguished coordinate row is needed. -/
theorem factorCubicsHaveCommonLinearFactor_of_hilbertBurch_contractedRowLine
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (gamma : Fin 3 → ℝ) (hgamma : gamma ≠ 0)
    (Y : Form 1) (hY : Y.1 ≠ 0)
    (hsLine : ∀ e : Fin 2, ∃ alpha : ℝ,
      (∑ j : Fin 3, gamma j • s e j) = alpha • Y)
    (haLine : ∀ i : Fin 5, ∃ beta : ℝ,
      (∑ j : Fin 3, gamma j • a i j) = beta • Y) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨r, hr, hq⟩ := hs
  choose alpha halpha using hsLine
  choose beta hbeta using haLine
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hgamma
  fin_cases k
  · let h : Fin 5 → Form 2 := fun i ↦ (r * (gamma 0)⁻¹) •
      (beta i • hilbertBurchMinors s 0 +
        formMul (alpha 1 • s 0 2 - alpha 0 • s 1 2) (a i 1) +
        formMul (alpha 0 • s 1 1 - alpha 1 • s 0 1) (a i 2))
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0' : s 0 0 = (gamma 0)⁻¹ •
        (alpha 0 • Y - gamma 1 • s 0 1 - gamma 2 • s 0 2) := by
      have heq := halpha 0
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 0 • Y - gamma 1 • s 0 1 - gamma 2 • s 0 2 =
            gamma 0 • s 0 0 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs1' : s 1 0 = (gamma 0)⁻¹ •
        (alpha 1 • Y - gamma 1 • s 1 1 - gamma 2 • s 1 2) := by
      have heq := halpha 1
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 1 • Y - gamma 1 • s 1 1 - gamma 2 • s 1 2 =
            gamma 0 • s 1 0 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hai' : a i 0 = (gamma 0)⁻¹ •
        (beta i • Y - gamma 1 • a i 1 - gamma 2 • a i 2) := by
      have heq := hbeta i
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          beta i • Y - gamma 1 • a i 1 - gamma 2 • a i 2 =
            gamma 0 • a i 0 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs0Val := congrArg Subtype.val hs0'
    have hs1Val := congrArg Subtype.val hs1'
    have haiVal := congrArg Subtype.val hai'
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul]
    rw [hs0Val, hs1Val, haiVal]
    simp [MvPolynomial.smul_eq_C_mul]
    ring
  · let h : Fin 5 → Form 2 := fun i ↦ (r * (gamma 1)⁻¹) •
      (formMul (alpha 0 • s 1 2 - alpha 1 • s 0 2) (a i 0) +
        beta i • hilbertBurchMinors s 1 +
        formMul (alpha 1 • s 0 0 - alpha 0 • s 1 0) (a i 2))
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0' : s 0 1 = (gamma 1)⁻¹ •
        (alpha 0 • Y - gamma 0 • s 0 0 - gamma 2 • s 0 2) := by
      have heq := halpha 0
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 0 • Y - gamma 0 • s 0 0 - gamma 2 • s 0 2 =
            gamma 1 • s 0 1 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs1' : s 1 1 = (gamma 1)⁻¹ •
        (alpha 1 • Y - gamma 0 • s 1 0 - gamma 2 • s 1 2) := by
      have heq := halpha 1
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 1 • Y - gamma 0 • s 1 0 - gamma 2 • s 1 2 =
            gamma 1 • s 1 1 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hai' : a i 1 = (gamma 1)⁻¹ •
        (beta i • Y - gamma 0 • a i 0 - gamma 2 • a i 2) := by
      have heq := hbeta i
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          beta i • Y - gamma 0 • a i 0 - gamma 2 • a i 2 =
            gamma 1 • a i 1 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs0Val := congrArg Subtype.val hs0'
    have hs1Val := congrArg Subtype.val hs1'
    have haiVal := congrArg Subtype.val hai'
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul]
    rw [hs0Val, hs1Val, haiVal]
    simp [MvPolynomial.smul_eq_C_mul]
    ring
  · let h : Fin 5 → Form 2 := fun i ↦ (r * (gamma 2)⁻¹) •
      (formMul (alpha 1 • s 0 1 - alpha 0 • s 1 1) (a i 0) +
        formMul (alpha 0 • s 1 0 - alpha 1 • s 0 0) (a i 1) +
        beta i • hilbertBurchMinors s 2)
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0' : s 0 2 = (gamma 2)⁻¹ •
        (alpha 0 • Y - gamma 0 • s 0 0 - gamma 1 • s 0 1) := by
      have heq := halpha 0
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 0 • Y - gamma 0 • s 0 0 - gamma 1 • s 0 1 =
            gamma 2 • s 0 2 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs1' : s 1 2 = (gamma 2)⁻¹ •
        (alpha 1 • Y - gamma 0 • s 1 0 - gamma 1 • s 1 1) := by
      have heq := halpha 1
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          alpha 1 • Y - gamma 0 • s 1 0 - gamma 1 • s 1 1 =
            gamma 2 • s 1 2 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hai' : a i 2 = (gamma 2)⁻¹ •
        (beta i • Y - gamma 0 • a i 0 - gamma 1 • a i 1) := by
      have heq := hbeta i
      rw [Fin.sum_univ_three] at heq
      have hsolve :
          beta i • Y - gamma 0 • a i 0 - gamma 1 • a i 1 =
            gamma 2 • a i 2 := by
        rw [← heq]
        abel
      rw [hsolve]
      exact (inv_smul_smul₀ hk _).symm
    have hs0Val := congrArg Subtype.val hs0'
    have hs1Val := congrArg Subtype.val hs1'
    have haiVal := congrArg Subtype.val hai'
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul]
    rw [hs0Val, hs1Val, haiVal]
    simp [MvPolynomial.smul_eq_C_mul]
    ring

/-- Sharp unconditional first-jet dichotomy at a real augmented-rank-two
component.  After a real row change, the seven transverse entries lie in
the two-dimensional maximal-linear plane.  If they span only a line, the
Hilbert--Burch determinant identity forces a common factor.  Consequently,
gcd-free data force those transverse entries to span the whole plane.

The remaining persistence argument is now confined to this full-plane
branch: choose two transverse entries as a basis and express the socle
minor through four-column cofactors. -/
theorem exists_real_transverseRow_commonFactor_or_spans_maximalPlane
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    ∃ gamma : Fin 3 → ℝ,
      gamma ≠ 0 ∧
      (FactorCubicsHaveCommonLinearFactor u ∨
        Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun i : Fin 7 ↦
            ∑ j : Fin 3, gamma j •
              essentialFlat33AugmentedColumns a s i j))) = 2) := by
  obtain ⟨gamma, hgamma, htransverse⟩ :=
    exists_real_annihilatingRow_with_transverseEntries_mem_maximalPlane
      a s m hreal hrank
  let v : Fin 7 → Form 1 := fun i ↦
    ∑ j : Fin 3, gamma j • essentialFlat33AugmentedColumns a s i j
  let V : Submodule ℝ (Form 1) := Submodule.span ℝ (Set.range v)
  let W := essentialFlat33MaximalLinearSubspace hflat m
  have hVle : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact htransverse i
  have hWdim : Module.finrank ℝ W = 2 :=
    finrank_essentialFlat33MaximalLinearSubspace_eq_two
      hflat h1 h2 m hreal
  have hVdimLe : Module.finrank ℝ V ≤ 2 := by
    exact (Submodule.finrank_mono hVle).trans_eq hWdim
  have haV (i : Fin 5) :
      (∑ j : Fin 3, gamma j • a i j) ∈ V := by
    have hi : v (factorColumnEmbedding i) ∈ V :=
      Submodule.subset_span ⟨factorColumnEmbedding i, rfl⟩
    fin_cases i <;>
      simpa [v, essentialFlat33AugmentedColumns, factorColumnEmbedding] using hi
  have hsV (e : Fin 2) :
      (∑ j : Fin 3, gamma j • s e j) ∈ V := by
    fin_cases e
    · have hi : v 5 ∈ V := Submodule.subset_span ⟨5, rfl⟩
      have hneg := V.neg_mem hi
      simpa [v, essentialFlat33AugmentedColumns] using hneg
    · have hi : v 6 ∈ V := Submodule.subset_span ⟨6, rfl⟩
      have hneg := V.neg_mem hi
      simpa [v, essentialFlat33AugmentedColumns] using hneg
  refine ⟨gamma, hgamma, ?_⟩
  by_cases hsmall : Module.finrank ℝ V ≤ 1
  · left
    by_cases hzero : Module.finrank ℝ V = 0
    · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hzero
      let Y : Form 1 := variableLinearForm 0
      have hYForm : Y ≠ 0 := variableLinearForm_ne_zero 0
      have hY : Y.1 ≠ 0 := by
        intro hzeroVal
        apply hYForm
        apply Subtype.ext
        exact hzeroVal
      apply factorCubicsHaveCommonLinearFactor_of_hilbertBurch_contractedRowLine
        hu h2 a s ha hs gamma hgamma Y hY
      · intro e
        refine ⟨0, ?_⟩
        have he := hsV e
        rw [hVbot] at he
        simpa using he
      · intro i
        refine ⟨0, ?_⟩
        have hi := haV i
        rw [hVbot] at hi
        simpa using hi
    · have hVdim : Module.finrank ℝ V = 1 := by omega
      obtain ⟨Y, hYForm, hV⟩ :=
        exists_nonzero_span_singleton_of_finrank_eq_one V hVdim
      have hY : Y.1 ≠ 0 := by
        intro hzeroVal
        apply hYForm
        apply Subtype.ext
        exact hzeroVal
      apply factorCubicsHaveCommonLinearFactor_of_hilbertBurch_contractedRowLine
        hu h2 a s ha hs gamma hgamma Y hY
      · intro e
        have he := hsV e
        rw [hV] at he
        obtain ⟨alpha, halpha⟩ := Submodule.mem_span_singleton.mp he
        exact ⟨alpha, halpha.symm⟩
      · intro i
        have hi := haV i
        rw [hV] at hi
        obtain ⟨beta, hbeta⟩ := Submodule.mem_span_singleton.mp hi
        exact ⟨beta, hbeta.symm⟩
  · right
    change Module.finrank ℝ V = 2
    omega

/-- Gcd-freeness removes the line branch of the preceding normal form:
some real row normalization has seven transverse first jets spanning the
entire two-dimensional maximal-linear plane. -/
theorem exists_real_transverseRow_spans_maximalPlane_of_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    ∃ gamma : Fin 3 → ℝ,
      gamma ≠ 0 ∧
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun i : Fin 7 ↦
          ∑ j : Fin 3, gamma j •
            essentialFlat33AugmentedColumns a s i j))) = 2 := by
  obtain ⟨gamma, hgamma, hfactor | hspan⟩ :=
    exists_real_transverseRow_commonFactor_or_spans_maximalPlane
      hu ell hflat h1 h2 a s ha hs m hreal hrank
  · exact (hgcdFree hfactor).elim
  · exact ⟨gamma, hgamma, hspan⟩

/-- Exact endpoint after the corrected normal-form classification.  In the
gcd-free real rank-two branch the full transverse plane is automatic; the
original existential socle-minor predicate is therefore equivalent to the
single remaining selected fixed-degree condition: one canonical pivot
minor has a cubic lift whose degree-six product lands in
`span(factors) * ker(rho₃)`.

This condition is strictly weaker than demanding transverse cofactor
persistence for every pivot and tail, which the square-zero exterior
algebra does not force even when the transverse entries span both maximal
directions. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_iff_fullPlane_and_selectedLanding
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
        hu ell hflat a s m sigma ↔
      (∃ gamma : Fin 3 → ℝ,
        gamma ≠ 0 ∧
        Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun i : Fin 7 ↦
            ∑ j : Fin 3, gamma j •
              essentialFlat33AugmentedColumns a s i j))) = 2) ∧
      ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
          (c : Fin 5 → Form 3),
        factorColumnEmbedding t ≠ x ∧
        factorColumnEmbedding t ≠ y ∧
        finColumnTwoRowMinor
            (essentialFlat33MaximalResidueAugmentedColumns a s m)
            x y r q ≠ 0 ∧
        flatRhoThreeVector hflat c =
          essentialFlat33AugmentedFactorPart
            (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
              hflat a s x y (factorColumnEmbedding t) r q) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat)) := by
  have hplane :=
    exists_real_transverseRow_spans_maximalPlane_of_gcdFree
      hu hgcdFree ell hflat h1 h2 a s ha hs m hreal hrank
  rw [hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_iff_degreeSixLanding]
  constructor
  · intro hselected
    exact ⟨hplane, hselected⟩
  · exact fun h ↦ h.2

/-- If one row of all five factor columns and both Hilbert--Burch columns is
contained in a common nonzero line, all five factor cubics have that line as
a common factor.  This is invariant under permutation of the three rows and
strictly generalizes the previously displayed normal chart. -/
theorem factorCubicsHaveCommonLinearFactor_of_hilbertBurch_rowLine
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (k : Fin 3) (Y : Form 1) (hY : Y.1 ≠ 0)
    (hsLine : ∀ e : Fin 2, ∃ alpha : ℝ, s e k = alpha • Y)
    (haLine : ∀ i : Fin 5, ∃ beta : ℝ, a i k = beta • Y) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨r, hr, hq⟩ := hs
  choose alpha halpha using hsLine
  choose beta hbeta using haLine
  fin_cases k
  · let h : Fin 5 → Form 2 := fun i ↦ r •
      (beta i • hilbertBurchMinors s 0 +
        formMul (alpha 1 • s 0 2 - alpha 0 • s 1 2) (a i 1) +
        formMul (alpha 0 • s 1 1 - alpha 1 • s 0 1) (a i 2))
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0 := congrArg Subtype.val (halpha 0)
    have hs1 := congrArg Subtype.val (halpha 1)
    have hai := congrArg Subtype.val (hbeta i)
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul] at hs0 hs1 hai ⊢
    rw [hs0, hs1, hai]
    ring
  · let h : Fin 5 → Form 2 := fun i ↦ r •
      (formMul (alpha 0 • s 1 2 - alpha 1 • s 0 2) (a i 0) +
        beta i • hilbertBurchMinors s 1 +
        formMul (alpha 1 • s 0 0 - alpha 0 • s 1 0) (a i 2))
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0 := congrArg Subtype.val (halpha 0)
    have hs1 := congrArg Subtype.val (halpha 1)
    have hai := congrArg Subtype.val (hbeta i)
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul] at hs0 hs1 hai ⊢
    rw [hs0, hs1, hai]
    ring
  · let h : Fin 5 → Form 2 := fun i ↦ r •
      (formMul (alpha 1 • s 0 1 - alpha 0 • s 1 1) (a i 0) +
        formMul (alpha 0 • s 1 0 - alpha 1 • s 0 0) (a i 1) +
        beta i • hilbertBurchMinors s 2)
    refine ⟨Y, h, hY, ?_⟩
    intro i
    change (admissiblePointCubics u hu i).1 = _
    rw [ha i]
    simp_rw [hq]
    have hs0 := congrArg Subtype.val (halpha 0)
    have hs1 := congrArg Subtype.val (halpha 1)
    have hai := congrArg Subtype.val (hbeta i)
    simp [h, hilbertBurchMinors, Fin.sum_univ_three, formMul,
      MvPolynomial.smul_eq_C_mul] at hs0 hs1 hai ⊢
    rw [hs0, hs1, hai]
    ring

/-- Contrapositive in its sharp general normal form.  The only remaining
matrix input is the explicit implication `hrowLine`: failure of transverse
cofactor persistence produces a row coordinate on which all seven columns
lie in one nonzero linear-form line. -/
theorem factorCubicsHaveCommonLinearFactor_of_not_persistence_and_rowLine
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hrowLine :
      ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
          hflat a s m sigma →
        ∃ (k : Fin 3) (Y : Form 1),
          Y.1 ≠ 0 ∧
          (∀ e : Fin 2, ∃ alpha : ℝ, s e k = alpha • Y) ∧
          (∀ i : Fin 5, ∃ beta : ℝ, a i k = beta • Y))
    (hfail : ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨k, Y, hY, hsLine, haLine⟩ := hrowLine hfail
  exact factorCubicsHaveCommonLinearFactor_of_hilbertBurch_rowLine
    hu h2 a s ha hs k Y hY hsLine haLine

/-- Gcd-freeness turns the concrete row-line classification into transverse
cofactor persistence.  This is the completed logical part of the desired
square-zero normal-form argument. -/
theorem transverseCofactorPersistence_of_gcdFree_rowLineClassification
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hrowLine :
      ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
          hflat a s m sigma →
        ∃ (k : Fin 3) (Y : Form 1),
          Y.1 ≠ 0 ∧
          (∀ e : Fin 2, ∃ alpha : ℝ, s e k = alpha • Y) ∧
          (∀ i : Fin 5, ∃ beta : ℝ, a i k = beta • Y)) :
    HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma := by
  by_contra hfail
  exact hgcdFree
    (factorCubicsHaveCommonLinearFactor_of_not_persistence_and_rowLine
      hu ell hflat h2 a s ha hs m sigma hrowLine hfail)

/-- Once the square-zero first-jet matrix calculation supplies the explicit
row-line classification, the original one-vector rank-two class follows. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_of_gcdFree_rowLineClassification
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hrowLine :
      ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
          hflat a s m sigma →
        ∃ (k : Fin 3) (Y : Form 1),
          Y.1 ≠ 0 ∧
          (∀ e : Fin 2, ∃ alpha : ℝ, s e k = alpha • Y) ∧
          (∀ i : Fin 5, ∃ beta : ℝ, a i k = beta • Y)) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
      hu ell hflat a s m sigma := by
  apply
    hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_of_transverseCofactorPersistence
      hu ell hflat h2 a s ha hs m hrank sigma
  exact transverseCofactorPersistence_of_gcdFree_rowLineClassification
    hu hgcdFree ell hflat h2 a s ha hs m sigma hrowLine

end TernarySextic
