import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoSocleLift
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeHonestClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # Transverse persistence in augmented residue rank two

The square-zero counterexample in the preceding module has only one
transverse determinant direction.  Its natural primitive-looking
Hilbert--Burch completion forces all five factor cubics to have a common
linear factor.  Thus the gcd-free hypothesis rules out that concrete
degeneration, but the currently available Hilbert--Burch API does not turn
gcd-freeness into surjectivity onto every local socle direction.

This file records both facts precisely.  First, it proves the common-factor
identity for the degenerate transverse chart.  Second, it isolates the
strictly local persistence statement that would finish the canonical
rank-two minor: its socle multiple must lie in the real span of augmented
maximal-cofactor relations.  Since those relations are honest polynomial
syzygies, this persistence statement implies the desired one-vector class
without any degree-six saturation assumption. -/

/-! ## The degenerate Hilbert--Burch chart is not gcd-free -/

/-- The two Hilbert--Burch rows underlying the transverse-rank-one
square-zero model. -/
def rankTwoDegenerateTransverseHilbertBurchRows
    (X Y Z : Form 1) : Fin 2 → Fin 3 → Form 1 :=
  ![![X, Y, 0], ![Z, X, Y]]

/-- Five complementary cofactor columns in the same chart. -/
def rankTwoDegenerateTransverseFactorColumns
    (X Y Z : Form 1) : Fin 5 → Fin 3 → Form 1 :=
  ![![X, 0, 0], ![Y, 0, 0], ![0, X, 0],
    ![0, Z, 0], ![0, 0, Y]]

/-- The five cubics obtained by multiplying the Hilbert--Burch minors by
the displayed factor columns. -/
def rankTwoDegenerateTransverseFactorCubics
    (X Y Z : Form 1) : RankFiveVec :=
  fun i ↦
    (∑ j : Fin 3, formMul
      (hilbertBurchMinors
        (rankTwoDegenerateTransverseHilbertBurchRows X Y Z) j)
      (rankTwoDegenerateTransverseFactorColumns X Y Z i j)).1

/-- The transverse-rank-one Hilbert--Burch chart is excluded exactly by the
gcd-free premise: every one of its five factor cubics is divisible by `Y`.

This is the global premise missing from the bare local counterexample.
It rules out that example, although it does not by itself supply the
stronger two-direction local determinant-surjectivity statement. -/
theorem rankTwoDegenerateTransverse_factorCubics_haveCommonLinearFactor
    (X Y Z : Form 1) (hY : Y.1 ≠ 0) :
    FactorCubicsHaveCommonLinearFactor
      (rankTwoDegenerateTransverseFactorCubics X Y Z) := by
  let h : Fin 5 → Form 2 :=
    ![formMul Y X, formMul Y Y, -formMul X X,
      -formMul X Z, formMul X X - formMul Y Z]
  refine ⟨Y, h, hY, ?_⟩
  intro i
  fin_cases i <;>
    simp [rankTwoDegenerateTransverseFactorCubics,
      rankTwoDegenerateTransverseHilbertBurchRows,
      rankTwoDegenerateTransverseFactorColumns, hilbertBurchMinors,
      h, Fin.sum_univ_succ, formMul] <;> ring

/-! ## The exact transverse persistence premise -/

/-- Real span of all full seven-coordinate augmented maximal-cofactor
relations.  Every generator has an honest exact cubic factor part. -/
def essentialFlat33AugmentedCofactorFlatSpan
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    Submodule ℝ (Fin 7 → FlatOperatorAlgebra hflat) :=
  Submodule.span ℝ
    (Set.range (fun p : Fin 7 × Fin 7 × Fin 7 × Fin 7 ↦
      essentialFlat33AugmentedCofactorFlatVector hflat a s
        p.1 p.2.1 p.2.2.1 p.2.2.2))

/-- The local first-jet persistence which the square-zero counterexample
fails: every visible canonical pivot-minor socle multiple is generated over
the residue real field by augmented maximal-cofactor relations. -/
def HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∀ (x y : Fin 7) (t : Fin 5) (r q : Fin 3),
    factorColumnEmbedding t ≠ x →
    factorColumnEmbedding t ≠ y →
    finColumnTwoRowMinor
        (essentialFlat33MaximalResidueAugmentedColumns a s m)
        x y r q ≠ 0 →
    sigma • essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
        (factorColumnEmbedding t) r q ∈
      essentialFlat33AugmentedCofactorFlatSpan hflat a s

/-- Any vector in the augmented cofactor span has an honest cubic-syzygy
factor part. -/
theorem essentialFlat33_factorPart_mem_classSpace_of_mem_cofactorFlatSpan
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (v : Fin 7 → FlatOperatorAlgebra hflat)
    (hv : v ∈ essentialFlat33AugmentedCofactorFlatSpan hflat a s) :
    essentialFlat33AugmentedFactorPart v ∈
      flatCubicSyzygyClassSpace hflat u hu := by
  change v ∈ Submodule.span ℝ
      (Set.range (fun p : Fin 7 × Fin 7 × Fin 7 × Fin 7 ↦
        essentialFlat33AugmentedCofactorFlatVector hflat a s
          p.1 p.2.1 p.2.2.1 p.2.2.2)) at hv
  refine Submodule.span_induction
    (p := fun z _ ↦
      essentialFlat33AugmentedFactorPartReal hflat z ∈
        flatCubicSyzygyClassSpace hflat u hu) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨w, x, y, z⟩, rfl⟩
    rw [show essentialFlat33AugmentedFactorPartReal hflat
        (essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z) =
      essentialFlat33AugmentedFactorPart
        (essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z) by
          rfl,
      essentialFlat33AugmentedFactorPart_cofactorFlatVector]
    exact
      flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
        hu ell hflat
          (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
          a s hs ha w x y z
  · simp
  · intro x y _hx _hy hx hy
    simpa using (flatCubicSyzygyClassSpace hflat u hu).add_mem hx hy
  · intro c x _hx hx
    simpa using (flatCubicSyzygyClassSpace hflat u hu).smul_mem c hx

/-- Transverse cofactor persistence closes the prescribed canonical
rank-two socle-minor class under the genuine Hilbert--Burch presentation.
No ambient cubic-restriction surjectivity or degree-six saturation is used. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_of_transverseCofactorPersistence
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hsHB : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hpersist : HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
      hu ell hflat a s m sigma := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 2 at hrank
  obtain ⟨x, y, r, q, hpivot⟩ :=
    exists_finColumnTwoRow_pivot_of_relationMap_finrank_two
      (essentialFlat33MaximalResidueAugmentedColumns a s m) hrank
  obtain ⟨t, htx, hty⟩ := exists_factorColumnEmbedding_ne_two x y
  have hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact relation_of_hasHilbertBurchMinors33
      (residualFunctional B p u) h2 s hsHB k
  refine ⟨x, y, t, r, q, htx, hty, hpivot, ?_⟩
  exact essentialFlat33_factorPart_mem_classSpace_of_mem_cofactorFlatSpan
    hu ell hflat h2 a s ha hs _
      (hpersist x y t r q htx hty hpivot)

end TernarySextic
