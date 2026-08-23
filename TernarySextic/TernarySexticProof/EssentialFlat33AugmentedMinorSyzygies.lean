import TernarySextic.TernarySexticProof.EssentialFlat33MinorSyzygies

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Augmented Hilbert--Burch minor syzygies in the essential `(3,3)` case

The five cofactor columns need not themselves have full rank at a point of
the apolar length-three scheme.  The correct local presentation appends the
two Hilbert--Burch columns of relations among the three quadratic generators.
This file records the resulting `3 × 7` maximal-minor relations and, crucially,
shows that their first five coordinates are honest cubic-coefficient
syzygies of the original five factor cubics.

This removes the artificial requirement that a relation annihilate the
three cofactor rows literally: it is enough for its row product to lie in the
two-dimensional Hilbert--Burch relation module. -/

/-- The alternating maximal-minor relation attached to four columns of a
`3 × 7` matrix of linear forms. -/
def sevenColumnThreeRowCofactorRelation
    (A : Fin 7 → Fin 3 → Form 1) (w x y z : Fin 7) : Fin 7 → Form 3 :=
  Pi.single w (-linearColumnDet3 (A x) (A y) (A z)) +
    Pi.single x (linearColumnDet3 (A w) (A y) (A z)) +
    Pi.single y (-linearColumnDet3 (A w) (A x) (A z)) +
    Pi.single z (linearColumnDet3 (A w) (A x) (A y))

private theorem sum_formMul_pi_single_left_seven
    {d e : ℕ} (k : Fin 7) (f : Form d) (g : Fin 7 → Form e) :
    ∑ i : Fin 7, formMul ((Pi.single k f : Fin 7 → Form d) i) (g i) =
      formMul f (g k) := by
  classical
  fin_cases k <;> simp [Fin.sum_univ_succ]

/-- The four-column alternating minors annihilate each row of a `3 × 7`
matrix. -/
theorem sevenColumnThreeRowCofactorRelation_row
    (A : Fin 7 → Fin 3 → Form 1) (w x y z : Fin 7) (j : Fin 3) :
    ∑ i : Fin 7,
      formMul (sevenColumnThreeRowCofactorRelation A w x y z i) (A i j) = 0 := by
  classical
  simp only [sevenColumnThreeRowCofactorRelation, Pi.add_apply,
    formMul_add_left, Finset.sum_add_distrib,
    sum_formMul_pi_single_left_seven]
  apply Subtype.ext
  fin_cases j <;> simp [linearColumnDet3, formMul] <;> ring

/-- Embed the five factor-column indices into the first five entries of the
augmented seven-column matrix. -/
def factorColumnEmbedding : Fin 5 → Fin 7 :=
  fun i ↦ ⟨i.1, by omega⟩

/-- Append the negatives of the two Hilbert--Burch syzygy columns to the
five factor-cofactor columns.  The signs make an augmented relation read
`A c = s b`. -/
def essentialFlat33AugmentedColumns
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Fin 7 → Fin 3 → Form 1 :=
  ![a 0, a 1, a 2, a 3, a 4, -s 0, -s 1]

/-- First-five-coordinate part of an augmented maximal-minor relation. -/
def essentialFlat33AugmentedCofactorRelation
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (w x y z : Fin 7) : Fin 5 → Form 3 :=
  let C := sevenColumnThreeRowCofactorRelation
    (essentialFlat33AugmentedColumns a s) w x y z
  ![C 0, C 1, C 2, C 3, C 4]

/-- The first five coordinates of an augmented cofactor relation map through
the five cofactor columns to the combination prescribed by its last two
coordinates. -/
theorem essentialFlat33AugmentedCofactorRelation_row
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (w x y z : Fin 7) (j : Fin 3) :
    (∑ i : Fin 5,
      formMul (essentialFlat33AugmentedCofactorRelation a s w x y z i)
        (a i j)) =
      formMul
          (sevenColumnThreeRowCofactorRelation
            (essentialFlat33AugmentedColumns a s) w x y z 5)
          (s 0 j) +
        formMul
          (sevenColumnThreeRowCofactorRelation
            (essentialFlat33AugmentedColumns a s) w x y z 6)
          (s 1 j) := by
  have hrow := sevenColumnThreeRowCofactorRelation_row
    (essentialFlat33AugmentedColumns a s) w x y z j
  apply Subtype.ext
  have hrowVal := congrArg Subtype.val hrow
  simp [Fin.sum_univ_succ, essentialFlat33AugmentedCofactorRelation,
    essentialFlat33AugmentedColumns, formMul] at hrowVal ⊢
  linear_combination hrowVal

/-- At a distinguished factor column, an augmented cofactor relation exposes
the negative determinant of the other three columns. -/
theorem essentialFlat33AugmentedCofactorRelation_apply_distinguished
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (t : Fin 5) (x y z : Fin 7)
    (htx : factorColumnEmbedding t ≠ x)
    (hty : factorColumnEmbedding t ≠ y)
    (htz : factorColumnEmbedding t ≠ z) :
    essentialFlat33AugmentedCofactorRelation a s
        (factorColumnEmbedding t) x y z t =
      -linearColumnDet3
        (essentialFlat33AugmentedColumns a s x)
        (essentialFlat33AugmentedColumns a s y)
        (essentialFlat33AugmentedColumns a s z) := by
  classical
  let A := essentialFlat33AugmentedColumns a s
  let C := sevenColumnThreeRowCofactorRelation A
    (factorColumnEmbedding t) x y z
  have hC : C (factorColumnEmbedding t) =
      -linearColumnDet3 (A x) (A y) (A z) := by
    simp [C, sevenColumnThreeRowCofactorRelation,
      htx.symm, hty.symm, htz.symm]
  change essentialFlat33AugmentedCofactorRelation a s
      (factorColumnEmbedding t) x y z t = _
  rw [show essentialFlat33AugmentedCofactorRelation a s
      (factorColumnEmbedding t) x y z t = C (factorColumnEmbedding t) by
    fin_cases t <;> rfl]
  simpa [A] using hC

/-- A nonvanishing augmented three-column minor in a maximal residue field
makes the corresponding honest augmented cofactor class locally nonzero. -/
theorem maximalResidueVector_flatRhoThreeVector_augmentedCofactor_ne_zero
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (t : Fin 5) (x y z : Fin 7)
    (htx : factorColumnEmbedding t ≠ x)
    (hty : factorColumnEmbedding t ≠ y)
    (htz : factorColumnEmbedding t ≠ z)
    (hminor : flatMaximalResidueQuotientMk hflat m
      (flatRhoThree hflat
        (linearColumnDet3
          (essentialFlat33AugmentedColumns a s x)
          (essentialFlat33AugmentedColumns a s y)
          (essentialFlat33AugmentedColumns a s z))) ≠ 0) :
    maximalResidueVector m
      (flatRhoThreeVector hflat
        (essentialFlat33AugmentedCofactorRelation a s
          (factorColumnEmbedding t) x y z)) ≠ 0 := by
  intro hzero
  have ht := congrFun hzero t
  change flatMaximalResidueQuotientMk hflat m
      (flatRhoThree hflat
        (essentialFlat33AugmentedCofactorRelation a s
          (factorColumnEmbedding t) x y z t)) = 0 at ht
  rw [essentialFlat33AugmentedCofactorRelation_apply_distinguished
    a s t x y z htx hty htz, map_neg] at ht
  exact hminor (neg_eq_zero.mp ht)

/-- Augmented maximal minors are exact cubic-coefficient syzygies of the five
factor cubics.  The two appended columns need only be honest linear
Hilbert--Burch syzygies of the three quadratic generators. -/
theorem essentialFlat33AugmentedCofactorRelation_mem_kernel
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (w x y z : Fin 7) :
    essentialFlat33AugmentedCofactorRelation a s w x y z ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  simp only [hu, formMul_val, Submodule.coe_sum]
  let C : Fin 7 → Form 3 :=
    sevenColumnThreeRowCofactorRelation
      (essentialFlat33AugmentedColumns a s) w x y z
  have hrows : ∀ j : Fin 3,
      (∑ i : Fin 5,
        formMul (essentialFlat33AugmentedCofactorRelation a s w x y z i)
          (a i j)) =
        formMul (C 5) (s 0 j) + formMul (C 6) (s 1 j) := by
    intro j
    exact essentialFlat33AugmentedCofactorRelation_row a s w x y z j
  have hrowsVal : ∀ j : Fin 3,
      (∑ i : Fin 5,
        (essentialFlat33AugmentedCofactorRelation a s w x y z i).1 *
          (a i j).1) =
        (C 5).1 * (s 0 j).1 + (C 6).1 * (s 1 j).1 := by
    intro j
    exact congrArg Subtype.val (hrows j)
  have hsVal : ∀ k : Fin 2,
      (∑ j : Fin 3, (q j).1 * (s k j).1) = 0 := by
    intro k
    exact congrArg Subtype.val (hs k)
  calc
    (∑ i : Fin 5, (∑ j : Fin 3, (q j).1 * (a i j).1) *
        (essentialFlat33AugmentedCofactorRelation a s w x y z i).1) =
        ∑ j : Fin 3, (q j).1 *
          (∑ i : Fin 5,
            (essentialFlat33AugmentedCofactorRelation a s w x y z i).1 *
              (a i j).1) := by
      simp [Fin.sum_univ_succ]
      ring
    _ = ∑ j : Fin 3, (q j).1 *
        ((C 5).1 * (s 0 j).1 + (C 6).1 * (s 1 j).1) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hrowsVal j]
    _ = (C 5).1 * (∑ j : Fin 3, (q j).1 * (s 0 j).1) +
        (C 6).1 * (∑ j : Fin 3, (q j).1 * (s 1 j).1) := by
      simp [Fin.sum_univ_succ]
      ring
    _ = 0 := by rw [hsVal 0, hsVal 1]; ring

/-- Every augmented Hilbert--Burch maximal-minor vector therefore gives an
honest flat cubic-syzygy class. -/
theorem flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (huAdm : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (hu : ∀ t : Fin 5,
      admissiblePointCubics u huAdm t =
        ∑ j : Fin 3, formMul (q j) (a t j))
    (w x y z : Fin 7) :
    flatRhoThreeVector hflat
        (essentialFlat33AugmentedCofactorRelation a s w x y z) ∈
      flatCubicSyzygyClassSpace hflat u huAdm := by
  exact ⟨essentialFlat33AugmentedCofactorRelation a s w x y z,
    essentialFlat33AugmentedCofactorRelation_mem_kernel
      q a s hs (admissiblePointCubics u huAdm) hu w x y z,
    rfl⟩

/-- Canonical essential `(3,3)` endpoint: the factor cofactor matrix and the
two primitive Hilbert--Burch columns can be chosen simultaneously, and every
four-column maximal minor of their augmented `3 × 7` matrix gives an honest
flat cubic-syzygy class. -/
theorem exists_essentialFlat33_all_augmentedCofactorClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    ∃ (a : Fin 5 → Fin 3 → Form 1) (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ i : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 i) (a t i)) ∧
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) ∧
      ∀ w x y z : Fin 7,
        flatRhoThreeVector hflat
            (essentialFlat33AugmentedCofactorRelation a s w x y z) ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨a, ha⟩ := exists_essentialFlat33_factorCofactors
    hu hfocp h1 h2 h3
  obtain ⟨s, _hsLI, hsrel, _hminors⟩ :=
    exists_hilbertBurchMinors33_of_flat_hilbert
      (residualFunctional B p u) h1 h2 h3
  have hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact hsrel k
  refine ⟨a, s, ha, hs, ?_⟩
  intro w x y z
  exact
    flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
      hu ell hflat
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      a s hs ha w x y z

end TernarySextic
