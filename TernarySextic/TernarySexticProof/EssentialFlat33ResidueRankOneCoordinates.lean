import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroRankOneNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Residue-rank-one coordinates in the essential `(3,3)` chart

This file records two unconditional pieces of the coordinate normalization
needed by the exceptional rank-one local chart.

First, an arbitrary `3 x 5` matrix over a field whose column map has rank one
has a common nonzero column direction.  Its relation equation is exactly one
scalar dot-product equation.  Second, the genuine Hilbert--Burch presentation
forces the two appended HB columns to have residue rank at most one at every
maximal component: all their `2 x 2` minors vanish already in the flat
operator algebra.

What is not asserted here is the remaining geometric classification from
augmented rank one to the fat-point direct sum
`span(g) = <xQ> ⊕ S₃(y,z)`. -/

open scoped BigOperators

private theorem threeRowRelationMap_piSingle
    {K : Type*} [Field K]
    (A : Fin 5 → Fin 3 → K) (i : Fin 5) (q : K) (j : Fin 3) :
    threeRowRelationMap A (Pi.single i q) j = q * A i j := by
  classical
  change (∑ k : Fin 5, (Pi.single i q : Fin 5 → K) k * A k j) = _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hki
    simp [Pi.single_eq_of_ne hki]

/-- Rank-one column normalization for a `3 x 5` matrix over any field.  The
same coefficients `alpha` identify its entire relation kernel with one
scalar equation. -/
theorem exists_rankOne_threeRowRelationMap_coordinates
    {K : Type*} [Field K]
    (A : Fin 5 → Fin 3 → K)
    (hrank : Module.finrank K
      (LinearMap.range (threeRowRelationMap A)) = 1) :
    ∃ (alpha : Fin 5 → K) (q : Fin 3 → K),
      q ≠ 0 ∧
      (∀ i j, A i j = alpha i * q j) ∧
      (∀ c : Fin 5 → K,
        threeRowRelationMap A c = 0 ↔
          ∑ i : Fin 5, c i * alpha i = 0) := by
  let T := threeRowRelationMap A
  have hrangeNe : LinearMap.range T ≠ ⊥ := by
    intro hbot
    rw [hbot] at hrank
    simp at hrank
  obtain ⟨q, hqRange, hqNe⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hrangeNe
  have hspanLe : K ∙ q ≤ LinearMap.range T := by
    exact (Submodule.span_singleton_le_iff_mem q (LinearMap.range T)).2 hqRange
  have hspanEq : LinearMap.range T = K ∙ q := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hspanLe
    rw [finrank_span_singleton hqNe, hrank]
  have hcolumn (i : Fin 5) : (fun j ↦ A i j) ∈ LinearMap.range T := by
    refine ⟨Pi.single i 1, ?_⟩
    funext j
    simpa using threeRowRelationMap_piSingle A i 1 j
  have hscaled (i : Fin 5) : ∃ a : K, (fun j ↦ A i j) = a • q := by
    have hi := hcolumn i
    rw [hspanEq, Submodule.mem_span_singleton] at hi
    obtain ⟨a, ha⟩ := hi
    exact ⟨a, ha.symm⟩
  choose alpha halpha using hscaled
  have hshape : ∀ i j, A i j = alpha i * q j := by
    intro i j
    have hij := congrFun (halpha i) j
    simpa only [Pi.smul_apply, smul_eq_mul] using hij
  refine ⟨alpha, q, hqNe, hshape, ?_⟩
  intro c
  have hmap : threeRowRelationMap A c =
      (∑ i : Fin 5, c i * alpha i) • q := by
    funext j
    change (∑ i : Fin 5, c i * A i j) = _
    simp only [hshape, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hmap]
  constructor
  · intro hzero
    exact (smul_eq_zero.mp hzero).resolve_right hqNe
  · intro hzero
    rw [hzero, zero_smul]

/-! ## The full seven-column augmented matrix -/

/-- Relation map of a `3 x 7` matrix. -/
def sevenColumnThreeRowRelationMap
    {K : Type*} [Field K] (A : Fin 7 → Fin 3 → K) :
    (Fin 7 → K) →ₗ[K] (Fin 3 → K) where
  toFun c j := ∑ i : Fin 7, c i * A i j
  map_add' := by
    intro c d
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp only [RingHom.id_apply]
    ring

private theorem sevenColumnThreeRowRelationMap_piSingle
    {K : Type*} [Field K]
    (A : Fin 7 → Fin 3 → K) (i : Fin 7) (q : K) (j : Fin 3) :
    sevenColumnThreeRowRelationMap A (Pi.single i q) j = q * A i j := by
  classical
  change (∑ k : Fin 7, (Pi.single i q : Fin 7 → K) k * A k j) = _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hki
    simp [Pi.single_eq_of_ne hki]

/-- Coordinate normalization for the full augmented matrix. -/
theorem exists_rankOne_sevenColumnThreeRowRelationMap_coordinates
    {K : Type*} [Field K]
    (A : Fin 7 → Fin 3 → K)
    (hrank : Module.finrank K
      (LinearMap.range (sevenColumnThreeRowRelationMap A)) = 1) :
    ∃ (beta : Fin 7 → K) (q : Fin 3 → K),
      q ≠ 0 ∧
      (∀ i j, A i j = beta i * q j) ∧
      (∀ z : Fin 7 → K,
        sevenColumnThreeRowRelationMap A z = 0 ↔
          ∑ i : Fin 7, z i * beta i = 0) := by
  let T := sevenColumnThreeRowRelationMap A
  have hrangeNe : LinearMap.range T ≠ ⊥ := by
    intro hbot
    rw [hbot] at hrank
    simp at hrank
  obtain ⟨q, hqRange, hqNe⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hrangeNe
  have hspanLe : K ∙ q ≤ LinearMap.range T :=
    (Submodule.span_singleton_le_iff_mem q (LinearMap.range T)).2 hqRange
  have hspanEq : LinearMap.range T = K ∙ q := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hspanLe
    rw [finrank_span_singleton hqNe, hrank]
  have hcolumn (i : Fin 7) : (fun j ↦ A i j) ∈ LinearMap.range T := by
    refine ⟨Pi.single i 1, ?_⟩
    funext j
    simpa using sevenColumnThreeRowRelationMap_piSingle A i 1 j
  have hscaled (i : Fin 7) : ∃ a : K, (fun j ↦ A i j) = a • q := by
    have hi := hcolumn i
    rw [hspanEq, Submodule.mem_span_singleton] at hi
    obtain ⟨a, ha⟩ := hi
    exact ⟨a, ha.symm⟩
  choose beta hbeta using hscaled
  have hshape : ∀ i j, A i j = beta i * q j := by
    intro i j
    have hij := congrFun (hbeta i) j
    simpa only [Pi.smul_apply, smul_eq_mul] using hij
  refine ⟨beta, q, hqNe, hshape, ?_⟩
  intro z
  have hmap : sevenColumnThreeRowRelationMap A z =
      (∑ i : Fin 7, z i * beta i) • q := by
    funext j
    change (∑ i : Fin 7, z i * A i j) = _
    simp only [hshape, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hmap]
  constructor
  · intro hzero
    exact (smul_eq_zero.mp hzero).resolve_right hqNe
  · intro hzero
    rw [hzero, zero_smul]

/-- Reduction of all seven augmented columns at a maximal component. -/
def essentialFlat33MaximalResidueAugmentedColumns
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 7 → Fin 3 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
  fun i j ↦ maximalResidueFlatRhoOne m
    (essentialFlat33AugmentedColumns a s i j)

/-- A rank-one augmented residue matrix therefore has a common column
direction and one scalar relation equation.  This is the exact finite
coordinate normalization available before the geometric fat-point
classification. -/
theorem exists_rankOne_essentialFlat33MaximalResidueAugmentedCoordinates
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (sevenColumnThreeRowRelationMap
            (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 1 →
      ∃ (beta : Fin 7 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (q : Fin 3 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      q ≠ 0 ∧
      (∀ i j,
        essentialFlat33MaximalResidueAugmentedColumns a s m i j =
          beta i * q j) ∧
      (∀ z : Fin 7 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
        sevenColumnThreeRowRelationMap
            (essentialFlat33MaximalResidueAugmentedColumns a s m) z = 0 ↔
          ∑ i : Fin 7, z i * beta i = 0) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  intro hrank
  exact exists_rankOne_sevenColumnThreeRowRelationMap_coordinates
    (essentialFlat33MaximalResidueAugmentedColumns a s m) hrank

/-! ## Hilbert--Burch residue minors -/

/-- The genuine HB minor presentation makes every `2 x 2` minor of its two
linear syzygy columns vanish in the flat operator algebra.  This is stronger
than a residue-field statement and uses no local rank assumption. -/
theorem flatRhoOne_hilbertBurchColumn_minors_eq_zero
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s) :
    ∀ j k : Fin 3,
      flatRhoOne hflat (s 0 j) * flatRhoOne hflat (s 1 k) =
        flatRhoOne hflat (s 0 k) * flatRhoOne hflat (s 1 j) := by
  obtain ⟨r, hr, hq⟩ := hs
  have hminor (i : Fin 3) :
      flatRhoTwo hflat (hilbertBurchMinors s i) = 0 := by
    have hzero : flatRhoTwo hflat
        (degreeTwoApolarQuadrics33 lambda h2 i) = 0 :=
      (flatRhoTwo_eq_zero_iff hflat _).2
        (degreeTwoApolarQuadrics33_mem lambda h2 i)
    rw [hq i, map_smul] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hr
  have h0 := hminor 0
  have h1 := hminor 1
  have h2' := hminor 2
  simp only [hilbertBurchMinors, map_sub, flatRhoTwo_formMul] at h0 h1 h2'
  have e0 := sub_eq_zero.mp h0
  have e1 := sub_eq_zero.mp h1
  have e2 := sub_eq_zero.mp h2'
  intro j k
  fin_cases j <;> fin_cases k
  · rfl
  · exact e2
  · exact e1.symm
  · exact e2.symm
  · rfl
  · exact e0
  · exact e1
  · exact e0.symm
  · rfl

@[simp] private theorem flatMaximalResidueQuotientMk_mul_rankOne
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (r s : FlatOperatorAlgebra hflat) :
    flatMaximalResidueQuotientMk hflat m (r * s) =
      flatMaximalResidueQuotientMk hflat m r *
        flatMaximalResidueQuotientMk hflat m s := rfl

/-- Hence the same minors vanish after reduction at every maximal component
of the flat length-three algebra. -/
theorem maximalResidue_hilbertBurchColumn_minors_eq_zero
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∀ j k : Fin 3,
      essentialFlat33MaximalResidueHilbertBurchColumns s m 0 j *
          essentialFlat33MaximalResidueHilbertBurchColumns s m 1 k =
        essentialFlat33MaximalResidueHilbertBurchColumns s m 0 k *
          essentialFlat33MaximalResidueHilbertBurchColumns s m 1 j := by
  intro j k
  have h := congrArg (flatMaximalResidueQuotientMk hflat m)
    (flatRhoOne_hilbertBurchColumn_minors_eq_zero hflat h2 s hs j k)
  simpa [essentialFlat33MaximalResidueHilbertBurchColumns,
    maximalResidueFlatRhoOne] using h

/-- Two columns in `K³` with all `2 x 2` minors zero span at most one
dimension.  This is the elementary coordinate-normalization step behind the
curvilinear/fat-point split. -/
theorem finrank_twoColumnRelationSpan_le_one_of_minors_eq_zero
    {K : Type*} [Field K]
    (S : Fin 2 → Fin 3 → K)
    (hminor : ∀ j k : Fin 3,
      S 0 j * S 1 k = S 0 k * S 1 j) :
    Module.finrank K (twoColumnRelationSpan S) ≤ 1 := by
  by_cases hS0 : S 0 = 0
  · have hle : twoColumnRelationSpan S ≤ K ∙ S 1 := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      fin_cases i
      · change S 0 ∈ K ∙ S 1
        rw [hS0]
        exact (K ∙ S 1).zero_mem
      · change S 1 ∈ K ∙ S 1
        exact Submodule.mem_span_singleton_self (S 1)
    calc
      Module.finrank K (twoColumnRelationSpan S) ≤
          Module.finrank K (K ∙ S 1) := Submodule.finrank_mono hle
      _ ≤ 1 := by
        by_cases hS1 : S 1 = 0
        · rw [hS1, Submodule.span_zero_singleton]
          simp
        · rw [finrank_span_singleton hS1]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hS0
    have hj0 : S 0 j ≠ 0 := by simpa using hj
    let a : K := S 1 j / S 0 j
    have hS1 : S 1 = a • S 0 := by
      funext k
      have hjk := hminor j k
      change S 1 k = a * S 0 k
      dsimp only [a]
      apply mul_left_cancel₀ hj0
      rw [hjk]
      field_simp [hj0]
    have hle : twoColumnRelationSpan S ≤ K ∙ S 0 := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      fin_cases i
      · change S 0 ∈ K ∙ S 0
        exact Submodule.mem_span_singleton_self (S 0)
      · change S 1 ∈ K ∙ S 0
        rw [hS1]
        exact (K ∙ S 0).smul_mem a
          (Submodule.mem_span_singleton_self (S 0))
    calc
      Module.finrank K (twoColumnRelationSpan S) ≤
          Module.finrank K (K ∙ S 0) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hS0

/-- Therefore genuine Hilbert--Burch columns span at most a line in every
maximal residue field. -/
theorem finrank_maximalResidue_hilbertBurchColumnSpan_le_one
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (twoColumnRelationSpan
        (essentialFlat33MaximalResidueHilbertBurchColumns s m)) ≤ 1 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  apply finrank_twoColumnRelationSpan_le_one_of_minors_eq_zero
  exact maximalResidue_hilbertBurchColumn_minors_eq_zero
    hflat h2 s hs m

end TernarySextic
