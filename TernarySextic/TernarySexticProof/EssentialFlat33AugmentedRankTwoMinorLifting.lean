import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedResidueRank
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticProductRangeLoss

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # The augmented residue-rank-two minor chart

At residue rank two, two columns and two rows form a nonzero `2 x 2`
pivot.  Adjoining any factor column outside the pivot gives a canonical
visible relation of the seven augmented columns.  Its polynomial `2 x 2`
minor lift has quadratic coefficients and annihilates the two pivot rows.

The third row is the exact remaining obstruction: it vanishes after
restriction to the selected maximal residue, but need not vanish as a
polynomial.  This file isolates correction of that one canonical row error
and proves that such a correction gives a visible honest quadratic syzygy,
hence a visible universal cubic-syzygy class. -/

open scoped BigOperators

/-! ## Finite rank-two pivot linear algebra -/

/-- A `2 x 2` minor of two columns and two rows of a finite three-row
matrix. -/
def finColumnTwoRowMinor
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y : Fin n) (r s : Fin 3) : K :=
  A x r * A y s - A y r * A x s

/-- The three-column relation made from the `2 x 2` minors in two selected
rows. -/
def finColumnTwoRowMinorRelation
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y z : Fin n) (r s : Fin 3) :
    Fin n → K :=
  Pi.single x (finColumnTwoRowMinor A y z r s) +
    Pi.single y (finColumnTwoRowMinor A z x r s) +
    Pi.single z (finColumnTwoRowMinor A x y r s)

private theorem sum_piSingle_mul_finColumn
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x : Fin n) (c : K) (j : Fin 3) :
    ∑ i : Fin n, (Pi.single x c : Fin n → K) i * A i j = c * A x j := by
  classical
  rw [Fintype.sum_eq_single x]
  · simp
  · intro i hix
    simp [Pi.single_eq_of_ne hix]

/-- The minor relation annihilates the first selected row. -/
theorem finColumnTwoRowMinorRelation_row_left
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y z : Fin n) (r s : Fin 3) :
    ∑ i : Fin n, finColumnTwoRowMinorRelation A x y z r s i * A i r = 0 := by
  classical
  simp only [finColumnTwoRowMinorRelation, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, sum_piSingle_mul_finColumn]
  simp [finColumnTwoRowMinor]
  ring

/-- The minor relation annihilates the second selected row. -/
theorem finColumnTwoRowMinorRelation_row_right
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y z : Fin n) (r s : Fin 3) :
    ∑ i : Fin n, finColumnTwoRowMinorRelation A x y z r s i * A i s = 0 := by
  classical
  simp only [finColumnTwoRowMinorRelation, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, sum_piSingle_mul_finColumn]
  simp [finColumnTwoRowMinor]
  ring

/-- Away from the two pivot columns, the adjoined column coordinate of the
minor relation is the pivot minor. -/
theorem finColumnTwoRowMinorRelation_apply_tail
    {K : Type*} [CommRing K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y z : Fin n) (r s : Fin 3)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    finColumnTwoRowMinorRelation A x y z r s z =
      finColumnTwoRowMinor A x y r s := by
  classical
  simp [finColumnTwoRowMinorRelation, hzx, hzy]

/-- Two independent vectors in three coordinates have a nonzero coordinate
`2 x 2` minor. -/
theorem exists_twoRowMinor_ne_zero_of_linearIndependent_fin_two
    {K : Type*} [Field K]
    (v : Fin 2 → Fin 3 → K) (hv : LinearIndependent K v) :
    ∃ r s : Fin 3, finColumnTwoRowMinor v 0 1 r s ≠ 0 := by
  rw [linearIndependent_fin2] at hv
  obtain ⟨hy, hnot⟩ := hv
  have hyr : ∃ r : Fin 3, v 1 r ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    funext r
    exact h r
  obtain ⟨r, hr⟩ := hyr
  let c : K := v 0 r / v 1 r
  have hcne : c • v 1 ≠ v 0 := hnot c
  have hcoord : ∃ s : Fin 3, c * v 1 s ≠ v 0 s := by
    by_contra h
    push Not at h
    apply hcne
    funext s
    change c * v 1 s = v 0 s
    exact h s
  obtain ⟨s, hs⟩ := hcoord
  refine ⟨r, s, ?_⟩
  intro hminor
  apply hs
  dsimp only [c]
  have hminor' : v 0 r * v 1 s = v 1 r * v 0 s :=
    sub_eq_zero.mp hminor
  field_simp [hr]
  exact hminor'

/-- Numerical residue rank two supplies an actual nonzero column/row pivot
minor. -/
theorem exists_finColumnTwoRow_pivot_of_relationMap_finrank_two
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K)
    (hrank : Module.finrank K
      (LinearMap.range (finThreeRowRelationMap A)) = 2) :
    ∃ (x y : Fin n) (r s : Fin 3),
      finColumnTwoRowMinor A x y r s ≠ 0 := by
  have hspan : Module.finrank K
      (Submodule.span K (Set.range A)) = 2 := by
    rw [← range_finThreeRowRelationMap_eq_span_columns A]
    exact hrank
  have hex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A)
  rw [hspan] at hex
  obtain ⟨v, hvMem, _hvSpan, hvLI⟩ := hex
  choose idx hidx using hvMem
  obtain ⟨r, s, hrs⟩ :=
    exists_twoRowMinor_ne_zero_of_linearIndependent_fin_two v hvLI
  refine ⟨idx 0, idx 1, r, s, ?_⟩
  simpa [finColumnTwoRowMinor, hidx] using hrs

/-- At rank two, the two-row minor relation in fact annihilates the third
row as well.  The pivot columns form a basis of the column range, so every
adjoined column is their linear combination. -/
theorem finColumnTwoRowMinorRelation_mem_ker_of_finrank_two
    {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Fin 3 → K) (x y z : Fin n) (r s : Fin 3)
    (hrank : Module.finrank K
      (LinearMap.range (finThreeRowRelationMap A)) = 2)
    (hpivot : finColumnTwoRowMinor A x y r s ≠ 0) :
    finColumnTwoRowMinorRelation A x y z r s ∈
      LinearMap.ker (finThreeRowRelationMap A) := by
  let v : Fin 2 → Fin 3 → K := ![A x, A y]
  have hvLI : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hcr := congrFun hc r
    have hcs := congrFun hc s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcr hcs
    change c 0 * A x r + c 1 * A y r = 0 at hcr
    change c 0 * A x s + c 1 * A y s = 0 at hcs
    have hc0 : c 0 = 0 := by
      have hmul : c 0 * finColumnTwoRowMinor A x y r s = 0 := by
        dsimp [finColumnTwoRowMinor]
        linear_combination hcr * A y s - hcs * A y r
      exact (mul_eq_zero.mp hmul).resolve_right hpivot
    have hc1 : c 1 = 0 := by
      have hmul : c 1 * finColumnTwoRowMinor A x y r s = 0 := by
        dsimp [finColumnTwoRowMinor]
        linear_combination hcs * A x r - hcr * A x s
      exact (mul_eq_zero.mp hmul).resolve_right hpivot
    fin_cases i
    · exact hc0
    · exact hc1
  let V := Submodule.span K (Set.range v)
  have hVle : V ≤ LinearMap.range (finThreeRowRelationMap A) := by
    rw [range_finThreeRowRelationMap_eq_span_columns]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  have hVdim : Module.finrank K V = 2 := by
    rw [finrank_span_eq_card hvLI]
    simp
  have hVeq : V = LinearMap.range (finThreeRowRelationMap A) :=
    Submodule.eq_of_le_of_finrank_eq hVle (hVdim.trans hrank.symm)
  have hzRange : A z ∈ LinearMap.range (finThreeRowRelationMap A) := by
    rw [range_finThreeRowRelationMap_eq_span_columns]
    exact Submodule.subset_span ⟨z, rfl⟩
  have hzV : A z ∈ V := by rwa [hVeq]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hzV
  rw [LinearMap.mem_ker]
  funext j
  change ∑ i : Fin n,
      finColumnTwoRowMinorRelation A x y z r s i * A i j = 0
  simp only [finColumnTwoRowMinorRelation, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, sum_piSingle_mul_finColumn]
  have hcoord (k : Fin 3) :
      c 0 * A x k + c 1 * A y k = A z k := by
    have hk := congrFun hc k
    simpa [v, Fin.sum_univ_two] using hk
  simp only [finColumnTwoRowMinor]
  rw [← hcoord r, ← hcoord s, ← hcoord j]
  ring

/-- Among the first five augmented columns, one avoids any two prescribed
indices. -/
theorem exists_factorColumnEmbedding_ne_two (x y : Fin 7) :
    ∃ t : Fin 5, factorColumnEmbedding t ≠ x ∧
      factorColumnEmbedding t ≠ y := by
  fin_cases x <;> fin_cases y <;>
    first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

/-! ## Polynomial lift of the pivot relation -/

/-- The quadratic `2 x 2` minor of two augmented linear columns. -/
def essentialFlat33AugmentedTwoRowMinor
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y : Fin 7) (r q : Fin 3) : Form 2 :=
  formMul (essentialFlat33AugmentedColumns a s x r)
      (essentialFlat33AugmentedColumns a s y q) -
    formMul (essentialFlat33AugmentedColumns a s y r)
      (essentialFlat33AugmentedColumns a s x q)

/-- Polynomial quadratic coefficients of the canonical pivot-minor
relation. -/
def essentialFlat33AugmentedTwoRowMinorRelation
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) : Fin 7 → Form 2 :=
  Pi.single x (essentialFlat33AugmentedTwoRowMinor a s y z r q) +
    Pi.single y (essentialFlat33AugmentedTwoRowMinor a s z x r q) +
    Pi.single z (essentialFlat33AugmentedTwoRowMinor a s x y r q)

/-- First five coefficients of the polynomial minor relation. -/
def essentialFlat33AugmentedTwoRowMinorFactorPart
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) : Fin 5 → Form 2 :=
  fun i ↦ essentialFlat33AugmentedTwoRowMinorRelation a s x y z r q
    (factorColumnEmbedding i)

/-- Last two coefficients of the polynomial minor relation.  Because the
augmented columns are `-s₀,-s₁`, these are exactly the two coefficients
subtracted in `essentialFlat33AugmentedQuadraticRowError`. -/
def essentialFlat33AugmentedTwoRowMinorHilbertBurchPart
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) : Fin 2 → Form 2 :=
  ![essentialFlat33AugmentedTwoRowMinorRelation a s x y z r q 5,
    essentialFlat33AugmentedTwoRowMinorRelation a s x y z r q 6]

private theorem sum_formMul_piSingle_left_seven_two
    (A : Fin 7 → Fin 3 → Form 1) (x : Fin 7)
    (c : Form 2) (j : Fin 3) :
    ∑ i : Fin 7, formMul ((Pi.single x c : Fin 7 → Form 2) i) (A i j) =
      formMul c (A x j) := by
  classical
  rw [Fintype.sum_eq_single x]
  · simp
  · intro i hix
    simp [Pi.single_eq_of_ne hix]

/-- The polynomial minor relation annihilates either pivot row. -/
theorem essentialFlat33AugmentedTwoRowMinorRelation_pivotRow
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q j : Fin 3)
    (hj : j = r ∨ j = q) :
    ∑ i : Fin 7,
      formMul (essentialFlat33AugmentedTwoRowMinorRelation
        a s x y z r q i) (essentialFlat33AugmentedColumns a s i j) = 0 := by
  classical
  rcases hj with rfl | rfl <;>
    simp only [essentialFlat33AugmentedTwoRowMinorRelation, Pi.add_apply,
      formMul_add_left, Finset.sum_add_distrib,
      sum_formMul_piSingle_left_seven_two] <;>
    apply Subtype.ext <;>
    simp [essentialFlat33AugmentedTwoRowMinor, formMul] <;> ring

/-- Splitting the seven coefficients into factor and Hilbert--Burch parts
recovers the quadratic augmented row error. -/
theorem essentialFlat33AugmentedQuadraticRowError_twoRowMinor_eq
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) :
    essentialFlat33AugmentedQuadraticRowError a s
        (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
        (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart a s x y z r q) =
      fun j ↦ ∑ i : Fin 7,
        formMul (essentialFlat33AugmentedTwoRowMinorRelation
          a s x y z r q i) (essentialFlat33AugmentedColumns a s i j) := by
  funext j
  apply Subtype.ext
  simp [essentialFlat33AugmentedQuadraticRowError,
    essentialFlat33AugmentedTwoRowMinorFactorPart,
    essentialFlat33AugmentedTwoRowMinorHilbertBurchPart,
    essentialFlat33AugmentedColumns, factorColumnEmbedding,
    Fin.sum_univ_succ, formMul]
  ring_nf

/-- Consequently the raw polynomial lift has zero error on the two pivot
rows. -/
theorem essentialFlat33AugmentedQuadraticRowError_twoRowMinor_pivotRow
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q j : Fin 3)
    (hj : j = r ∨ j = q) :
    essentialFlat33AugmentedQuadraticRowError a s
        (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
        (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart a s x y z r q) j =
      0 := by
  rw [essentialFlat33AugmentedQuadraticRowError_twoRowMinor_eq]
  exact essentialFlat33AugmentedTwoRowMinorRelation_pivotRow
    a s x y z r q j hj

/-- At residue rank two, the only possibly nonzero polynomial row error of
the raw pivot-minor lift restricts to zero at the chosen component.  Thus it
really is an invisible one-row correction problem, rather than an additional
rank hypothesis. -/
theorem essentialFlat33AugmentedQuadraticRowError_twoRowMinor_mem_maximalIdeal
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x y z : Fin 7) (r q : Fin 3)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hpivot : finColumnTwoRowMinor
      (essentialFlat33MaximalResidueAugmentedColumns a s m)
      x y r q ≠ 0) :
    ∀ j : Fin 3,
      flatRhoThree hflat
          (essentialFlat33AugmentedQuadraticRowError a s
            (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
            (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart
              a s x y z r q) j) ∈ m.asIdeal := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided := Ideal.instIsTwoSided m.asIdeal
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let qm := @Ideal.Quotient.mk
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 2 at hrank
  have hrelation :=
    finColumnTwoRowMinorRelation_mem_ker_of_finrank_two
      (essentialFlat33MaximalResidueAugmentedColumns a s m)
      x y z r q hrank hpivot
  intro j
  have hj := congrFun (LinearMap.mem_ker.mp hrelation) j
  change (∑ i : Fin 7,
      finColumnTwoRowMinorRelation
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          x y z r q i *
        essentialFlat33MaximalResidueAugmentedColumns a s m i j) = 0 at hj
  simp only [finColumnTwoRowMinorRelation, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, sum_piSingle_mul_finColumn] at hj
  apply (@Ideal.Quotient.eq_zero_iff_mem
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
      (flatRhoThree hflat
        (essentialFlat33AugmentedQuadraticRowError a s
          (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
          (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart
            a s x y z r q) j)) twoSided).mp
  change qm (flatRhoThree hflat
      (essentialFlat33AugmentedQuadraticRowError a s
        (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
        (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart
          a s x y z r q) j)) = 0
  rw [essentialFlat33AugmentedQuadraticRowError_twoRowMinor_eq]
  simp only [essentialFlat33AugmentedTwoRowMinorRelation, Pi.add_apply,
    formMul_add_left, Finset.sum_add_distrib,
    sum_formMul_piSingle_left_seven_two, map_add,
    flatRhoThree_formMul, map_mul]
  simp only [essentialFlat33AugmentedTwoRowMinor, map_sub,
    flatRhoTwo_formMul, map_mul]
  change
      finColumnTwoRowMinor
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          y z r q *
          essentialFlat33MaximalResidueAugmentedColumns a s m x j +
        finColumnTwoRowMinor
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          z x r q *
          essentialFlat33MaximalResidueAugmentedColumns a s m y j +
        finColumnTwoRowMinor
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          x y r q *
          essentialFlat33MaximalResidueAugmentedColumns a s m z j = 0
  exact hj

/-- At the adjoined factor column, the polynomial coefficient is the pivot
minor. -/
theorem essentialFlat33AugmentedTwoRowMinorFactorPart_apply_tail
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
    (htx : factorColumnEmbedding t ≠ x)
    (hty : factorColumnEmbedding t ≠ y) :
    essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
        (factorColumnEmbedding t) r q t =
      essentialFlat33AugmentedTwoRowMinor a s x y r q := by
  classical
  simp [essentialFlat33AugmentedTwoRowMinorFactorPart,
    essentialFlat33AugmentedTwoRowMinorRelation, htx, hty]

/-! ## The exact one-row correction premise and endpoint -/

/-- Correction of the canonical pivot-minor row error by quadratic
coefficients invisible at the selected residue.  Rank two already makes the
raw error invisible; this predicate is exactly the remaining assertion that
the error lies in the image of invisible coefficients. -/
def CorrectsEssentialFlat33RankTwoPivotMinorAt
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) : Prop :=
  ∀ (x y : Fin 7) (r q : Fin 3) (t : Fin 5),
    finColumnTwoRowMinor
        (essentialFlat33MaximalResidueAugmentedColumns a s m)
        x y r q ≠ 0 →
    factorColumnEmbedding t ≠ x → factorColumnEmbedding t ≠ y →
    ∃ (df : Fin 5 → Form 2) (dg : Fin 2 → Form 2),
      (∀ i : Fin 5, flatRhoTwo hflat (df i) ∈ m.asIdeal) ∧
      (∀ k : Fin 2, flatRhoTwo hflat (dg k) ∈ m.asIdeal) ∧
      essentialFlat33AugmentedQuadraticRowError a s df dg =
        essentialFlat33AugmentedQuadraticRowError a s
          (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
            (factorColumnEmbedding t) r q)
          (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart a s x y
            (factorColumnEmbedding t) r q)

private theorem augmentedTwoRowMinor_tail_residue
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
    (htx : factorColumnEmbedding t ≠ x)
    (hty : factorColumnEmbedding t ≠ y) :
    flatMaximalResidueQuotientMk hflat m
        (flatRhoTwo hflat
          (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
            (factorColumnEmbedding t) r q t)) =
      finColumnTwoRowMinor
        (essentialFlat33MaximalResidueAugmentedColumns a s m)
        x y r q := by
  rw [essentialFlat33AugmentedTwoRowMinorFactorPart_apply_tail
    a s x y t r q htx hty]
  simp [essentialFlat33AugmentedTwoRowMinor,
    finColumnTwoRowMinor,
    essentialFlat33MaximalResidueAugmentedColumns,
    maximalResidueFlatRhoOne]

private theorem rankTwo_augmentedQuadraticRowError_sub
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (f df : Fin 5 → Form 2) (g dg : Fin 2 → Form 2) :
    essentialFlat33AugmentedQuadraticRowError a s
        (f - df) (g - dg) =
      essentialFlat33AugmentedQuadraticRowError a s f g -
        essentialFlat33AugmentedQuadraticRowError a s df dg := by
  funext j
  apply Subtype.ext
  simp [essentialFlat33AugmentedQuadraticRowError,
    Fin.sum_univ_succ, formMul]
  ring

/-- Residue rank two plus correction of the canonical one-row error gives
a visible exact vector in the augmented quadratic kernel. -/
theorem exists_visibleAugmentedQuadraticKernel_of_residueRankTwo_and_pivotCorrection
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hcorrect : CorrectsEssentialFlat33RankTwoPivotMinorAt a s m) :
    ∃ (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
      essentialFlat33AugmentedQuadraticRowError a s f g = 0 ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 2 at hrank
  obtain ⟨x, y, r, q, hpivot⟩ :=
    exists_finColumnTwoRow_pivot_of_relationMap_finrank_two
      (essentialFlat33MaximalResidueAugmentedColumns a s m) hrank
  obtain ⟨t, htx, hty⟩ := exists_factorColumnEmbedding_ne_two x y
  obtain ⟨df, dg, hdf, hdg, hrow⟩ :=
    hcorrect x y r q t hpivot htx hty
  let f₀ := essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
    (factorColumnEmbedding t) r q
  let g₀ := essentialFlat33AugmentedTwoRowMinorHilbertBurchPart a s x y
    (factorColumnEmbedding t) r q
  refine ⟨f₀ - df, g₀ - dg, ?_, ?_⟩
  · have hsub := rankTwo_augmentedQuadraticRowError_sub a s f₀ df g₀ dg
    rw [hrow, sub_self] at hsub
    exact hsub
  · intro hzero
    have ht := congrFun hzero t
    change flatMaximalResidueQuotientMk hflat m
        (flatRhoTwo hflat (f₀ t - df t)) = 0 at ht
    rw [map_sub, map_sub] at ht
    have hdfZero : flatMaximalResidueQuotientMk hflat m
        (flatRhoTwo hflat (df t)) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr (hdf t)
    rw [hdfZero, sub_zero] at ht
    have hpivotEq := augmentedTwoRowMinor_tail_residue
      a s m x y t r q htx hty
    change flatMaximalResidueQuotientMk hflat m
        (flatRhoTwo hflat (f₀ t)) = _ at hpivotEq
    rw [hpivotEq] at ht
    exact hpivot ht

/-- In a genuine essential presentation, the preceding exact quadratic
kernel vector is an honest universally stable class and is visible at the
rank-two maximal component. -/
theorem exists_visibleUniversalQuadraticClass_of_augmentedResidueRankTwo
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hcorrect : CorrectsEssentialFlat33RankTwoPivotMinorAt a s m) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ universalFlatCubicSyzygySubmodule hflat u hu ∧
        maximalResidueVector m c ≠ 0 := by
  obtain ⟨f, g, hrow, hvis⟩ :=
    exists_visibleAugmentedQuadraticKernel_of_residueRankTwo_and_pivotCorrection
      a s m hrank hcorrect
  have hfKernel : f ∈ LinearMap.ker
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) :=
    mem_quadraticSyzygyKernel_of_augmentedHilbertBurchRelation
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      a s hs (admissiblePointCubics u hu) ha f g
      (fun j ↦ sub_eq_zero.mp (congrFun hrow j))
  let c := flatRhoTwoVector hflat f
  have hcClass : c ∈ flatQuadraticSyzygyClassSpace hflat u hu :=
    ⟨f, hfKernel, rfl⟩
  refine ⟨c, ?_, hvis⟩
  exact essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
    hflat u hu h1 h2 hcClass

/-- Fixed-presentation form of the remaining rank-two correction theorem.
It asks for the canonical pivot-minor correction only at maximal components
whose augmented residue rank is two. -/
def HasEssentialFlat33RankTwoPivotMinorCorrections
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) →
    CorrectsEssentialFlat33RankTwoPivotMinorAt a s m

/-- The previously isolated all-row correction theorem implies the sharper
rank-two premise, because rank two makes every canonical pivot-minor error
invisible.  The converse is deliberately not asserted. -/
theorem rankTwoPivotMinorCorrections_of_augmentedQuadraticRowCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hcorrect : HasEssentialFlat33AugmentedQuadraticRowCorrection
      (hflat := hflat) a s) :
    HasEssentialFlat33RankTwoPivotMinorCorrections
      (hflat := hflat) a s := by
  intro m hrank x y r q t hpivot _htx _hty
  obtain ⟨df, dg, hdf, hdg, hrow⟩ :=
    hcorrect m
      (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
        (factorColumnEmbedding t) r q)
      (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart a s x y
        (factorColumnEmbedding t) r q)
      (essentialFlat33AugmentedQuadraticRowError_twoRowMinor_mem_maximalIdeal
        a s m x y (factorColumnEmbedding t) r q hrank hpivot)
  exact ⟨df, dg, hdf, hdg, hrow⟩

/-- The branch-level output: every augmented-rank-two component sees a
nonzero honest universal class. -/
def HasEssentialFlat33VisibleUniversalClassesAtAugmentedRankTwo
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) →
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ universalFlatCubicSyzygySubmodule hflat u hu ∧
        maximalResidueVector m c ≠ 0

/-- Correcting the one canonical invisible third-row error closes the whole
augmented-residue-rank-two branch for a genuine essential presentation. -/
theorem essentialFlat33_visibleUniversalClassesAtAugmentedRankTwo_of_pivotCorrections
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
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
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (hcorrect : HasEssentialFlat33RankTwoPivotMinorCorrections
      (hflat := hflat) a s) :
    HasEssentialFlat33VisibleUniversalClassesAtAugmentedRankTwo
      hu ell hflat a s := by
  intro m hrank
  exact exists_visibleUniversalQuadraticClass_of_augmentedResidueRankTwo
    hu ell hflat h1 h2 a s ha hs m hrank (hcorrect m hrank)

end TernarySextic
