import TernarySextic.TernarySexticProof.EssentialFlat33ResidueRankOneCoordinates
import TernarySextic.TernarySexticProof.EssentialRankBounds

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Residue rank of the essential augmented matrix

The essential `(3,3)` presentation has seven columns: five factor-cofactor
columns and two (negated) Hilbert--Burch columns.  This file packages their
reduction at a maximal component as a linear map over the residue field.

The resulting rank is the natural invariant for separating the ordinary
rank-two/rank-three Cramer charts from the exceptional rank-one fat-point
chart.  No geometric classification is asserted here; the results below are
the finite-dimensional rank/nullity and rank-zero facts used by that
classification.
-/

/-- A finite family of three-row columns, viewed as its coefficient-to-row
linear map. -/
def finThreeRowRelationMap
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) :
    (Fin n → K) →ₗ[K] (Fin 3 → K) where
  toFun c j := ∑ i : Fin n, c i * A i j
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

private theorem finThreeRowRelationMap_piSingle
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (i : Fin n) (q : K) :
    finThreeRowRelationMap A (Pi.single i q) = q • A i := by
  classical
  funext j
  change (∑ k : Fin n, (Pi.single i q : Fin n → K) k * A k j) =
    q * A i j
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hki
    simp [Pi.single_eq_of_ne hki]

/-- The range of the row map is exactly the span of its columns. -/
theorem range_finThreeRowRelationMap_eq_span_columns
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) :
    LinearMap.range (finThreeRowRelationMap A) =
      Submodule.span K (Set.range A) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    have hsum : finThreeRowRelationMap A c = ∑ i : Fin n, c i • A i := by
      funext j
      change (∑ i : Fin n, c i * A i j) =
        (∑ i : Fin n, c i • A i) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _hi ↦
      Submodule.smul_mem _ (c i)
        (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simpa using finThreeRowRelationMap_piSingle A i 1

/-- Any finite three-row matrix has rank at most three. -/
theorem finrank_range_finThreeRowRelationMap_le_three
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) :
    Module.finrank K (LinearMap.range (finThreeRowRelationMap A)) ≤ 3 := by
  exact (LinearMap.range (finThreeRowRelationMap A)).finrank_le.trans_eq
    (by simp)

/-- Rank-nullity for a finite three-row matrix, in numerical form. -/
theorem finrank_range_add_finrank_ker_finThreeRowRelationMap
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) :
    Module.finrank K (LinearMap.range (finThreeRowRelationMap A)) +
        Module.finrank K (LinearMap.ker (finThreeRowRelationMap A)) = n := by
  simpa using (finThreeRowRelationMap A).finrank_range_add_finrank_ker

/-- Seven augmented columns always leave at least four residue relations. -/
theorem four_le_finrank_ker_finSevenThreeRowRelationMap
    {K : Type*} [Field K]
    (A : Fin 7 → Fin 3 → K) :
    4 ≤ Module.finrank K (LinearMap.ker (finThreeRowRelationMap A)) := by
  have hrange := finrank_range_finThreeRowRelationMap_le_three A
  have hnull := finrank_range_add_finrank_ker_finThreeRowRelationMap A
  omega

/-- Rank zero is equivalent to literal vanishing of every column. -/
theorem finrank_range_finThreeRowRelationMap_eq_zero_iff
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) :
    Module.finrank K (LinearMap.range (finThreeRowRelationMap A)) = 0 ↔
      ∀ i : Fin n, A i = 0 := by
  rw [Submodule.finrank_eq_zero,
    range_finThreeRowRelationMap_eq_span_columns]
  constructor
  · intro h i
    have hi : A i ∈ Submodule.span K (Set.range A) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [h] at hi
    simpa using hi
  · intro h
    apply le_antisymm
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [h i]
    exact Submodule.zero_mem _
    exact bot_le

/-- The augmented three-row relation map over a maximal residue field. -/
def essentialFlat33MaximalResidueAugmentedRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    (Fin 7 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) →ₗ[
        FlatOperatorAlgebra hflat ⧸ m.asIdeal]
      (Fin 3 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  exact sevenColumnThreeRowRelationMap
    (essentialFlat33MaximalResidueAugmentedColumns a s m)

/-- The augmented residue rank is at most three. -/
theorem finrank_essentialFlat33_maximalResidueAugmentedRange_le_three
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) ≤ 3 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
    (LinearMap.range (finThreeRowRelationMap
      (essentialFlat33MaximalResidueAugmentedColumns a s m))) ≤ 3
  exact finrank_range_finThreeRowRelationMap_le_three _

/-- The augmented residue kernel has dimension at least four. -/
theorem four_le_finrank_essentialFlat33_maximalResidueAugmentedKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    4 ≤ Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.ker
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change 4 ≤ Module.finrank _
    (LinearMap.ker (finThreeRowRelationMap
      (essentialFlat33MaximalResidueAugmentedColumns a s m)))
  exact four_le_finrank_ker_finSevenThreeRowRelationMap _

/-- Exact augmented rank-nullity at a maximal component. -/
theorem finrank_range_add_finrank_ker_essentialFlat33_maximalResidueAugmented
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) +
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.ker
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 7 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) +
    Module.finrank _
      (LinearMap.ker (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 7
  exact finrank_range_add_finrank_ker_finThreeRowRelationMap _

/-- Rank zero says precisely that all five factor columns and both appended
Hilbert--Burch columns vanish at the selected residue. -/
theorem finrank_essentialFlat33_maximalResidueAugmentedRange_eq_zero_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 0 ↔
      (∀ i : Fin 5,
        essentialFlat33MaximalResidueFactorColumns a m i = 0) ∧
      (∀ k : Fin 2,
        essentialFlat33MaximalResidueHilbertBurchColumns s m k = 0) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 0 ↔ _
  have hzero := finrank_range_finThreeRowRelationMap_eq_zero_iff
    (essentialFlat33MaximalResidueAugmentedColumns a s m)
  constructor
  · intro hrank
    have h := hzero.mp hrank
    constructor
    · intro i
      funext j
      have hij := congrFun (h (factorColumnEmbedding i)) j
      fin_cases i
      · change maximalResidueFlatRhoOne m (a 0 j) = 0 at hij ⊢
        exact hij
      · change maximalResidueFlatRhoOne m (a 1 j) = 0 at hij ⊢
        exact hij
      · change maximalResidueFlatRhoOne m (a 2 j) = 0 at hij ⊢
        exact hij
      · change maximalResidueFlatRhoOne m (a 3 j) = 0 at hij ⊢
        exact hij
      · change maximalResidueFlatRhoOne m (a 4 j) = 0 at hij ⊢
        exact hij
    · intro k
      funext j
      fin_cases k
      · have hij := congrFun (h (5 : Fin 7)) j
        change maximalResidueFlatRhoOne m (-s 0 j) = 0 at hij
        change maximalResidueFlatRhoOne m (s 0 j) = 0
        have hneg : maximalResidueFlatRhoOne m (-s 0 j) =
            -maximalResidueFlatRhoOne m (s 0 j) := by
          change flatMaximalResidueQuotientMk hflat m
              (flatRhoOne hflat (-s 0 j)) =
            -flatMaximalResidueQuotientMk hflat m
              (flatRhoOne hflat (s 0 j))
          rw [map_neg, map_neg]
        rw [hneg] at hij
        exact neg_eq_zero.mp hij
      · have hij := congrFun (h (6 : Fin 7)) j
        change maximalResidueFlatRhoOne m (-s 1 j) = 0 at hij
        change maximalResidueFlatRhoOne m (s 1 j) = 0
        have hneg : maximalResidueFlatRhoOne m (-s 1 j) =
            -maximalResidueFlatRhoOne m (s 1 j) := by
          change flatMaximalResidueQuotientMk hflat m
              (flatRhoOne hflat (-s 1 j)) =
            -flatMaximalResidueQuotientMk hflat m
              (flatRhoOne hflat (s 1 j))
          rw [map_neg, map_neg]
        rw [hneg] at hij
        exact neg_eq_zero.mp hij
  · rintro ⟨ha, hs⟩
    apply hzero.mpr
    intro i
    funext j
    fin_cases i
    · change maximalResidueFlatRhoOne m (a 0 j) = 0
      exact congrFun (ha 0) j
    · change maximalResidueFlatRhoOne m (a 1 j) = 0
      exact congrFun (ha 1) j
    · change maximalResidueFlatRhoOne m (a 2 j) = 0
      exact congrFun (ha 2) j
    · change maximalResidueFlatRhoOne m (a 3 j) = 0
      exact congrFun (ha 3) j
    · change maximalResidueFlatRhoOne m (a 4 j) = 0
      exact congrFun (ha 4) j
    · change maximalResidueFlatRhoOne m (-s 0 j) = 0
      have hneg : maximalResidueFlatRhoOne m (-s 0 j) =
          -maximalResidueFlatRhoOne m (s 0 j) := by
        change flatMaximalResidueQuotientMk hflat m
            (flatRhoOne hflat (-s 0 j)) =
          -flatMaximalResidueQuotientMk hflat m
            (flatRhoOne hflat (s 0 j))
        rw [map_neg, map_neg]
      have hs0 := congrFun (hs 0) j
      change maximalResidueFlatRhoOne m (s 0 j) = 0 at hs0
      rw [hneg, hs0, neg_zero]
    · change maximalResidueFlatRhoOne m (-s 1 j) = 0
      have hneg : maximalResidueFlatRhoOne m (-s 1 j) =
          -maximalResidueFlatRhoOne m (s 1 j) := by
        change flatMaximalResidueQuotientMk hflat m
            (flatRhoOne hflat (-s 1 j)) =
          -flatMaximalResidueQuotientMk hflat m
            (flatRhoOne hflat (s 1 j))
        rw [map_neg, map_neg]
      have hs1 := congrFun (hs 1) j
      change maximalResidueFlatRhoOne m (s 1 j) = 0 at hs1
      rw [hneg, hs1, neg_zero]

/-- The five factor columns span a subspace of the augmented residue range. -/
theorem range_threeRowRelationMap_factor_le_augmentedResidueRange
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    LinearMap.range
        (threeRowRelationMap
          (essentialFlat33MaximalResidueFactorColumns a m)) ≤
      LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change LinearMap.range
      (finThreeRowRelationMap
        (essentialFlat33MaximalResidueFactorColumns a m)) ≤ _
  change _ ≤ LinearMap.range
      (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))
  rw [range_finThreeRowRelationMap_eq_span_columns]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [range_finThreeRowRelationMap_eq_span_columns]
  apply Submodule.subset_span
  refine ⟨factorColumnEmbedding i, ?_⟩
  funext j
  fin_cases i <;> rfl

/-- In particular, augmented residue rank one forces factor-column rank at
most one.  This is the exact input to the rank-one coordinate lemma. -/
theorem finrank_factorResidueRange_le_one_of_augmentedResidueRank_one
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (threeRowRelationMap
          (essentialFlat33MaximalResidueFactorColumns a m))) ≤ 1 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  exact (Submodule.finrank_mono
    (range_threeRowRelationMap_factor_le_augmentedResidueRange a s m)).trans_eq
      hrank

private theorem finrank_binaryCubics_le_four_of_ne_top
    (W : Submodule ℝ (Form 1)) (hW : W ≠ ⊤) :
    Module.finrank ℝ (binaryCubics W) ≤ 4 := by
  have hWle : Module.finrank ℝ W ≤ 3 := by
    simpa [finrank_form_one] using W.finrank_le
  have hWneThree : Module.finrank ℝ W ≠ 3 := by
    intro hdim
    apply hW
    apply Submodule.eq_top_of_finrank_eq
    simpa [finrank_form_one] using hdim
  have hWsmall : Module.finrank ℝ W ≤ 2 := by omega
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hzero | hpos
  · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hzero
    rw [hbot]
    rw [binaryCubics, binaryQuadrics, submoduleProduct_bot_left]
    simp
  · by_cases hone : Module.finrank ℝ W = 1
    · exact finrank_binaryCubics_le_one_of_finrank_eq_one W hone |>.trans (by omega)
    · have htwo : Module.finrank ℝ W = 2 := by omega
      exact finrank_binaryCubics_le_four_of_finrank_eq_two W htwo

/-- In a genuine essential `(3,3)` factor presentation, the augmented
residue matrix cannot have rank zero.  Indeed, rank zero puts every entry of
the factor and Hilbert--Burch matrices in the real linear preimage `W` of the
selected maximal ideal.  The Hilbert--Burch minors then lie in
`binaryQuadrics W`, hence all five factor cubics lie in `binaryCubics W`.
Since `W` is proper in the three-dimensional space of linear forms, that
cubic space has dimension at most four, contradicting independence of the
five admissible cubics. -/
theorem one_le_finrank_essentialFlat33_maximalResidueAugmentedRange
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    {ell : Form 1}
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
    (m : MaximalSpectrum
      (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    1 ≤ Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
      (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  by_contra hrank
  have hrankZero : Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 0 := by
    omega
  obtain ⟨haZero, hsZero⟩ :=
    (finrank_essentialFlat33_maximalResidueAugmentedRange_eq_zero_iff
      a s m).mp hrankZero
  let W : Submodule ℝ (Form 1) :=
    (maximalIdealRealSubmodule m).comap (flatRhoOne hflat)
  have hWne : W ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ :=
      flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2 (1 :
        FlatOperatorAlgebra hflat)
    have hxW : x ∈ W := by rw [htop]; exact Submodule.mem_top
    have honeMem : (1 : FlatOperatorAlgebra hflat) ∈ m.asIdeal := by
      have hxW' : flatRhoOne hflat x ∈
          maximalIdealRealSubmodule m := hxW
      change flatRhoOne hflat x ∈ m.asIdeal at hxW'
      rwa [hx] at hxW'
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one m.asIdeal).mpr honeMem)
  have haW (i : Fin 5) (j : Fin 3) : a i j ∈ W := by
    change flatRhoOne hflat (a i j) ∈ maximalIdealRealSubmodule m
    change flatRhoOne hflat (a i j) ∈ m.asIdeal
    have hij := congrFun (haZero i) j
    change maximalResidueFlatRhoOne m (a i j) = 0 at hij
    change Submodule.Quotient.mk (p := m.asIdeal)
      (flatRhoOne hflat (a i j)) = 0 at hij
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hij
  have hsW (k : Fin 2) (j : Fin 3) : s k j ∈ W := by
    change flatRhoOne hflat (s k j) ∈ maximalIdealRealSubmodule m
    change flatRhoOne hflat (s k j) ∈ m.asIdeal
    have hkj := congrFun (hsZero k) j
    change maximalResidueFlatRhoOne m (s k j) = 0 at hkj
    change Submodule.Quotient.mk (p := m.asIdeal)
      (flatRhoOne hflat (s k j)) = 0 at hkj
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hkj
  have hminorW (j : Fin 3) :
      hilbertBurchMinors s j ∈ binaryQuadrics W := by
    fin_cases j
    · exact Submodule.sub_mem _
        (formMul_mem_binaryQuadrics (hsW 0 1) (hsW 1 2))
        (formMul_mem_binaryQuadrics (hsW 0 2) (hsW 1 1))
    · exact Submodule.sub_mem _
        (formMul_mem_binaryQuadrics (hsW 0 2) (hsW 1 0))
        (formMul_mem_binaryQuadrics (hsW 0 0) (hsW 1 2))
    · exact Submodule.sub_mem _
        (formMul_mem_binaryQuadrics (hsW 0 0) (hsW 1 1))
        (formMul_mem_binaryQuadrics (hsW 0 1) (hsW 1 0))
  obtain ⟨r, _hr, hq⟩ := hs
  have hqW (j : Fin 3) :
      degreeTwoApolarQuadrics33 (residualFunctional B p u) h2 j ∈
        binaryQuadrics W := by
    rw [hq j]
    exact Submodule.smul_mem _ r (hminorW j)
  have htermW (t : Fin 5) (j : Fin 3) :
      formMul
        (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2 j)
        (a t j) ∈ binaryCubics W := by
    have hcomm :
        formMul
            (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2 j)
            (a t j) =
          formMul (a t j)
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) := by
      apply Subtype.ext
      exact formMul_comm _ _
    rw [hcomm]
    exact formMul_mem_binaryCubics (haW t j) (hqW j)
  have hcubicW (t : Fin 5) :
      admissiblePointCubics u hu t ∈ binaryCubics W := by
    rw [ha t]
    exact Submodule.sum_mem _ fun j _hj ↦ htermW t j
  have hspanLe :
      Submodule.span ℝ (Set.range (admissiblePointCubics u hu)) ≤
        binaryCubics W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact hcubicW t
  have hspanDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu))) = 5 := by
    rw [finrank_span_eq_card
      (admissiblePointCubics_linearIndependent hu hli)]
    simp
  have hmono := Submodule.finrank_mono hspanLe
  have hbinary := finrank_binaryCubics_le_four_of_ne_top W hWne
  rw [hspanDim] at hmono
  omega

/-- Consequently, the augmented residue rank has exactly the three cases
one, two, and three.  The rank-one alternative is intentionally left
unclassified: it includes both square-zero and curvilinear local algebras. -/
theorem finrank_essentialFlat33_maximalResidueAugmentedRange_cases
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    {ell : Form 1}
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
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    let rank := Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m))
    rank = 1 ∨ rank = 2 ∨ rank = 3 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have hlo := one_le_finrank_essentialFlat33_maximalResidueAugmentedRange
    hu hli hflat h1 h2 a s ha hs m
  have hhi :=
    finrank_essentialFlat33_maximalResidueAugmentedRange_le_three a s m
  omega

end TernarySextic
