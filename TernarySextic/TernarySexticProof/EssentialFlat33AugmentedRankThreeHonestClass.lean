import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedMinorSyzygies
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedResidueRank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The augmented-rank-three honest local class

At a maximal component where the augmented `3 × 7` Hilbert--Burch matrix
has residue rank three, three of its columns have nonzero determinant.  A
fourth column can be chosen among the five factor columns.  The associated
alternating maximal-minor relation is then an honest cubic-coefficient
syzygy and its factor part is visible in the selected residue.

This is the unconditional rank-three Cramer contribution.  Notice that it
asserts honest realization of the cofactor relation itself; it does not
silently assert honest realization after multiplication by an arbitrary
socle element.
-/

private theorem exists_column_not_mem_of_span_eq_top_of_ne_top
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K)
    (hspan : Submodule.span K (Set.range A) = ⊤)
    (S : Submodule K (Fin 3 → K)) (hS : S ≠ ⊤) :
    ∃ i : Fin n, A i ∉ S := by
  by_contra h
  push Not at h
  have hle : Submodule.span K (Set.range A) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [hspan] at hle
  exact hS (top_unique hle)

/-- A seven-column three-row matrix of rank three contains three linearly
independent columns. -/
theorem exists_linearIndependent_three_columns_of_finrank_range_eq_three
    {K : Type*} [Field K]
    (A : Fin 7 → Fin 3 → K)
    (hrank : Module.finrank K
      (LinearMap.range (finThreeRowRelationMap A)) = 3) :
    ∃ x y z : Fin 7,
      LinearIndependent K ![A x, A y, A z] := by
  have hspanDim : Module.finrank K
      (Submodule.span K (Set.range A)) = 3 := by
    rw [← range_finThreeRowRelationMap_eq_span_columns]
    exact hrank
  have hspan : Submodule.span K (Set.range A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using hspanDim
  let empty : Fin 0 → (Fin 3 → K) := Fin.elim0
  have hempty : LinearIndependent K empty := by
    rw [Fintype.linearIndependent_iff]
    intro g _hg i
    exact Fin.elim0 i
  have hbot : Submodule.span K (Set.range empty) = ⊥ := by
    simp [empty]
  obtain ⟨x, hx⟩ :=
    exists_column_not_mem_of_span_eq_top_of_ne_top A hspan ⊥ (by simp)
  let vx : Fin 1 → (Fin 3 → K) := Fin.cons (A x) empty
  have hvx : LinearIndependent K vx := by
    apply hempty.fin_cons
    simpa [hbot] using hx
  have hvxDim : Module.finrank K
      (Submodule.span K (Set.range vx)) = 1 := by
    simpa using finrank_span_eq_card hvx
  have hvxNe : Submodule.span K (Set.range vx) ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank K
        (Submodule.span K (Set.range vx)) = 3 := by
      rw [htop]
      simp
    omega
  obtain ⟨y, hy⟩ :=
    exists_column_not_mem_of_span_eq_top_of_ne_top A hspan _ hvxNe
  let vyx : Fin 2 → (Fin 3 → K) := Fin.cons (A y) vx
  have hvyx : LinearIndependent K vyx := hvx.fin_cons hy
  have hvyxDim : Module.finrank K
      (Submodule.span K (Set.range vyx)) = 2 := by
    simpa using finrank_span_eq_card hvyx
  have hvyxNe : Submodule.span K (Set.range vyx) ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank K
        (Submodule.span K (Set.range vyx)) = 3 := by
      rw [htop]
      simp
    omega
  obtain ⟨z, hz⟩ :=
    exists_column_not_mem_of_span_eq_top_of_ne_top A hspan _ hvyxNe
  have hzLI : LinearIndependent K (Fin.cons (A z) vyx) := hvyx.fin_cons hz
  refine ⟨z, y, x, ?_⟩
  simpa [vyx, vx, empty, Matrix.cons_val_zero, Matrix.cons_val_one] using hzLI

/-- The coordinate determinant of three three-row columns over a field. -/
def threeColumnScalarDet
    {K : Type*} [CommRing K]
    (x y z : Fin 3 → K) : K :=
  x 0 * (y 1 * z 2) - x 0 * (y 2 * z 1) -
    x 1 * (y 0 * z 2) + x 1 * (y 2 * z 0) +
    x 2 * (y 0 * z 1) - x 2 * (y 1 * z 0)

/-- Three independent columns have nonzero coordinate determinant. -/
theorem threeColumnScalarDet_ne_zero_of_linearIndependent
    {K : Type*} [Field K]
    (x y z : Fin 3 → K)
    (hlin : LinearIndependent K ![x, y, z]) :
    threeColumnScalarDet x y z ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) K := fun i j ↦ ![x, y, z] j i
  have hcols : LinearIndependent K M.col := by
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro g hg j
    apply hlin g
    · funext i
      have hi := congrFun hg i
      fin_cases i <;> simpa [M, Fin.sum_univ_succ] using hi
  have hunitM : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp hcols
  have hunitDet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hunitM
  have hdet : M.det ≠ 0 := hunitDet.ne_zero
  have hdetEq : M.det = threeColumnScalarDet x y z := by
    simp [M, threeColumnScalarDet, Matrix.det_fin_three]
    ring
  rw [hdetEq] at hdet
  exact hdet

/-- Reduction of the tagged cubic determinant is the ordinary determinant
of the three reduced linear columns. -/
theorem maximalResidue_flatRhoThree_linearColumnDet3
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x y z : Fin 3 → Form 1) :
    flatMaximalResidueQuotientMk hflat m
        (flatRhoThree hflat (linearColumnDet3 x y z)) =
      threeColumnScalarDet
        (fun j ↦ maximalResidueFlatRhoOne m (x j))
        (fun j ↦ maximalResidueFlatRhoOne m (y j))
        (fun j ↦ maximalResidueFlatRhoOne m (z j)) := by
  have hmul (r t : FlatOperatorAlgebra hflat) :
      flatMaximalResidueQuotientMk hflat m (r * t) =
        flatMaximalResidueQuotientMk hflat m r *
          flatMaximalResidueQuotientMk hflat m t := rfl
  have hterm (a b c : Form 1) :
      flatMaximalResidueQuotientMk hflat m
          (flatRhoThree hflat (formMul a (formMul b c))) =
        maximalResidueFlatRhoOne m a *
          (maximalResidueFlatRhoOne m b * maximalResidueFlatRhoOne m c) := by
    have hcomm : formMul a (formMul b c) = formMul (formMul b c) a := by
      apply Subtype.ext
      simp [formMul]
      ring
    rw [hcomm, flatRhoThree_formMul, flatRhoTwo_formMul, hmul, hmul]
    change
      flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat b) *
          flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat c) *
          flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat a) =
        flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat a) *
          (flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat b) *
            flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat c))
    ring
  have h012 := hterm (x 0) (y 1) (z 2)
  have h021 := hterm (x 0) (y 2) (z 1)
  have h102 := hterm (x 1) (y 0) (z 2)
  have h120 := hterm (x 1) (y 2) (z 0)
  have h201 := hterm (x 2) (y 0) (z 1)
  have h210 := hterm (x 2) (y 1) (z 0)
  simp only [linearColumnDet3, map_sub, map_add]
  rw [h012, h021, h102, h120, h201, h210]
  rfl

/-- Augmented residue rank three produces a nonvanishing three-column
minor. -/
theorem exists_nonzero_augmentedResidueMinor_of_rank_three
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3) :
    ∃ x y z : Fin 7,
      flatMaximalResidueQuotientMk hflat m
        (flatRhoThree hflat
          (linearColumnDet3
            (essentialFlat33AugmentedColumns a s x)
            (essentialFlat33AugmentedColumns a s y)
            (essentialFlat33AugmentedColumns a s z))) ≠ 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let A := essentialFlat33MaximalResidueAugmentedColumns a s m
  have hrank' : Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range (finThreeRowRelationMap A)) = 3 := by
    simpa [essentialFlat33MaximalResidueAugmentedRelationMap, A] using hrank
  obtain ⟨x, y, z, hlin⟩ :=
    exists_linearIndependent_three_columns_of_finrank_range_eq_three A hrank'
  refine ⟨x, y, z, ?_⟩
  rw [maximalResidue_flatRhoThree_linearColumnDet3]
  apply threeColumnScalarDet_ne_zero_of_linearIndependent
  simpa [A, essentialFlat33MaximalResidueAugmentedColumns,
    maximalResidueFlatRhoOne] using hlin

/-- Among five factor columns there is one outside any prescribed three
augmented indices. -/
theorem exists_factorColumnEmbedding_ne_three (x y z : Fin 7) :
    ∃ t : Fin 5,
      factorColumnEmbedding t ≠ x ∧
      factorColumnEmbedding t ≠ y ∧
      factorColumnEmbedding t ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> native_decide

/-- The unconditional pointwise output of the augmented-rank-three branch:
one augmented maximal-minor relation is an honest cubic syzygy and remains
visible in the selected factor residue. -/
theorem exists_visible_honest_augmentedCofactorClass_of_rank_three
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
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3) :
    ∃ (t : Fin 5) (x y z : Fin 7),
      factorColumnEmbedding t ≠ x ∧
      factorColumnEmbedding t ≠ y ∧
      factorColumnEmbedding t ≠ z ∧
      flatRhoThreeVector hflat
          (essentialFlat33AugmentedCofactorRelation a s
            (factorColumnEmbedding t) x y z) ∈
        flatCubicSyzygyClassSpace hflat u hu ∧
      maximalResidueVector m
        (flatRhoThreeVector hflat
          (essentialFlat33AugmentedCofactorRelation a s
            (factorColumnEmbedding t) x y z)) ≠ 0 := by
  obtain ⟨x, y, z, hminor⟩ :=
    exists_nonzero_augmentedResidueMinor_of_rank_three a s m hrank
  obtain ⟨t, htx, hty, htz⟩ :=
    exists_factorColumnEmbedding_ne_three x y z
  refine ⟨t, x, y, z, htx, hty, htz, ?_, ?_⟩
  · exact
      flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
        hu ell hflat
        (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
        a s hs ha (factorColumnEmbedding t) x y z
  · exact
      maximalResidueVector_flatRhoThreeVector_augmentedCofactor_ne_zero
        hflat a s m t x y z htx hty htz hminor

/-- The full seven-coordinate flat restriction of an augmented cofactor
relation. -/
def essentialFlat33AugmentedCofactorFlatVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (w x y z : Fin 7) : Fin 7 → FlatOperatorAlgebra hflat :=
  fun i ↦ flatRhoThree hflat
    (sevenColumnThreeRowCofactorRelation
      (essentialFlat33AugmentedColumns a s) w x y z i)

/-- The full augmented cofactor vector is an exact relation over the flat
operator algebra. -/
theorem essentialFlat33AugmentedCofactorFlatVector_mem_kernel
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (w x y z : Fin 7) :
    essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z ∈
      LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) := by
  apply LinearMap.mem_ker.mpr
  funext j
  change ∑ i : Fin 7,
      flatRhoThree hflat
          (sevenColumnThreeRowCofactorRelation
            (essentialFlat33AugmentedColumns a s) w x y z i) *
        flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j) = 0
  apply sum_flatRhoThree_mul_flatRhoOne_eq_zero_of_sum_formMul_eq_zero
  exact sevenColumnThreeRowCofactorRelation_row
    (essentialFlat33AugmentedColumns a s) w x y z j

/-- Its first five coordinates are exactly the previously defined honest
factor-cofactor class. -/
theorem essentialFlat33AugmentedFactorPart_cofactorFlatVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (w x y z : Fin 7) :
    essentialFlat33AugmentedFactorPart
        (essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z) =
      flatRhoThreeVector hflat
        (essentialFlat33AugmentedCofactorRelation a s w x y z) := by
  funext i
  fin_cases i <;> rfl

/-- Local-space version of the rank-three endpoint.  It supplies a visible
local augmented relation whose factor restriction is already an honest
cubic-syzygy class. -/
theorem exists_visible_localRelation_honest_factorClass_of_rank_three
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
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3) :
    ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart z.1 ∈
        flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨t, x, y, z, htx, hty, htz, hclass, hvis⟩ :=
    exists_visible_honest_augmentedCofactorClass_of_rank_three
      hu ell hflat h2 a s ha hs m hrank
  let v : Fin 7 → FlatOperatorAlgebra hflat :=
    essentialFlat33AugmentedCofactorFlatVector hflat a s
      (factorColumnEmbedding t) x y z
  have hvker : v ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    essentialFlat33AugmentedCofactorFlatVector_mem_kernel
      hflat a s (factorColumnEmbedding t) x y z
  have hvlocal : v ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m := by
    apply (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m v).mpr
    intro j
    rw [LinearMap.mem_ker.mp hvker]
    exact m.asIdeal.zero_mem
  let vLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨v, hvlocal⟩
  refine ⟨vLocal, ?_, ?_⟩
  · intro hinvis
    have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m v).mp hinvis
    apply hvis
    rw [← essentialFlat33AugmentedFactorPart_cofactorFlatVector
      hflat a s (factorColumnEmbedding t) x y z]
    exact hzero.2
  · rw [essentialFlat33AugmentedFactorPart_cofactorFlatVector
      hflat a s (factorColumnEmbedding t) x y z]
    exact hclass

end TernarySextic
