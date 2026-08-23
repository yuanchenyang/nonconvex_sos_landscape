import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankThree

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Three-row cofactor syzygies in the essential `(3,3)` branch -/

/-- Determinant of three columns of tagged linear forms. -/
def linearColumnDet3
    (x y z : Fin 3 → Form 1) : Form 3 :=
  formMul (x 0) (formMul (y 1) (z 2)) -
    formMul (x 0) (formMul (y 2) (z 1)) -
    formMul (x 1) (formMul (y 0) (z 2)) +
    formMul (x 1) (formMul (y 2) (z 0)) +
    formMul (x 2) (formMul (y 0) (z 1)) -
    formMul (x 2) (formMul (y 1) (z 0))

/-- The alternating maximal-minor relation attached to any ordered four
columns.  Repetitions are allowed; in that case the corresponding `Pi.single`
terms simply combine. -/
def fourColumnThreeRowCofactorRelation
    (a : Fin 5 → Fin 3 → Form 1) (w x y z : Fin 5) : Fin 5 → Form 3 :=
  Pi.single w (-linearColumnDet3 (a x) (a y) (a z)) +
    Pi.single x (linearColumnDet3 (a w) (a y) (a z)) +
    Pi.single y (-linearColumnDet3 (a w) (a x) (a z)) +
    Pi.single z (linearColumnDet3 (a w) (a x) (a y))

/-- Summing a product against a vector supported in one coordinate evaluates
that coordinate. -/
private theorem sum_formMul_pi_single_left
    {d e : ℕ} (k : Fin 5) (f : Form d) (g : Fin 5 → Form e) :
    ∑ i : Fin 5, formMul ((Pi.single k f : Fin 5 → Form d) i) (g i) =
      formMul f (g k) := by
  classical
  fin_cases k <;> simp [Fin.sum_univ_succ]

/-- The arbitrary four-column alternating minors annihilate every row. -/
theorem fourColumnThreeRowCofactorRelation_row
    (a : Fin 5 → Fin 3 → Form 1) (w x y z : Fin 5) (j : Fin 3) :
    ∑ i : Fin 5,
      formMul (fourColumnThreeRowCofactorRelation a w x y z i) (a i j) = 0 := by
  classical
  simp only [fourColumnThreeRowCofactorRelation, Pi.add_apply,
    formMul_add_left, Finset.sum_add_distrib,
    sum_formMul_pi_single_left]
  apply Subtype.ext
  fin_cases j <;> simp [linearColumnDet3, formMul] <;> ring

/-- Any four-column cofactor vector is an exact cubic-coefficient syzygy after
factoring the five cubics through the three quadratic generators. -/
theorem fourColumnThreeRowCofactorRelation_mem_kernel
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5, u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (w x y z : Fin 5) :
    fourColumnThreeRowCofactorRelation a w x y z ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  simp only [hu, formMul_val, Submodule.coe_sum]
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 3,
          (q j).1 * (a i j).1 *
            (fourColumnThreeRowCofactorRelation a w x y z i).1 := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.sum_mul]
    _ = ∑ j : Fin 3, ∑ i : Fin 5,
          (q j).1 * (a i j).1 *
            (fourColumnThreeRowCofactorRelation a w x y z i).1 := by
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, (q j).1 *
          (∑ i : Fin 5,
            (fourColumnThreeRowCofactorRelation a w x y z i).1 * (a i j).1) := by
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
    _ = 0 := by
        have hrowVal (j : Fin 3) :
            (∑ i : Fin 5,
              (fourColumnThreeRowCofactorRelation a w x y z i).1 *
                (a i j).1) = 0 := by
          exact congrArg Subtype.val
            (fourColumnThreeRowCofactorRelation_row a w x y z j)
        simp [hrowVal]

/-- Alternating maximal-minor relation on the first four columns of a
`3 × 5` matrix. -/
def firstFourThreeRowCofactorRelation
    (a : Fin 5 → Fin 3 → Form 1) : Fin 5 → Form 3 :=
  ![-linearColumnDet3 (a 1) (a 2) (a 3),
    linearColumnDet3 (a 0) (a 2) (a 3),
    -linearColumnDet3 (a 0) (a 1) (a 3),
    linearColumnDet3 (a 0) (a 1) (a 2), 0]

/-- The alternating maximal minors annihilate each of the three rows. -/
theorem firstFourThreeRowCofactorRelation_row
    (a : Fin 5 → Fin 3 → Form 1) (j : Fin 3) :
    ∑ i : Fin 5,
      formMul (firstFourThreeRowCofactorRelation a i) (a i j) = 0 := by
  apply Subtype.ext
  fin_cases j <;>
    simp [firstFourThreeRowCofactorRelation, linearColumnDet3,
      formMul, Fin.sum_univ_succ] <;> ring

/-- If the five cubics factor through three quadratic generators with
linear cofactor rows, the alternating maximal-minor vector is an exact
cubic-coefficient syzygy. -/
theorem firstFourThreeRowCofactorRelation_mem_kernel
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j)) :
    firstFourThreeRowCofactorRelation a ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  rw [LinearMap.mem_ker]
  rw [indexedFormMulMap_apply]
  apply Subtype.ext
  (simp [hu, firstFourThreeRowCofactorRelation,
    linearColumnDet3, formMul, Fin.sum_univ_succ]
    ; ring)

/-- An arbitrary four-column cofactor relation gives an honest flat cubic
syzygy class. -/
theorem flatRhoThreeVector_fourColumnThreeRowCofactorRelation_mem_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (huAdm : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (hu : ∀ t : Fin 5,
      admissiblePointCubics u huAdm t =
        ∑ j : Fin 3, formMul (q j) (a t j))
    (w x y z : Fin 5) :
    flatRhoThreeVector hflat
        (fourColumnThreeRowCofactorRelation a w x y z) ∈
      flatCubicSyzygyClassSpace hflat u huAdm := by
  exact ⟨fourColumnThreeRowCofactorRelation a w x y z,
    fourColumnThreeRowCofactorRelation_mem_kernel
      q a (admissiblePointCubics u huAdm) hu w x y z, rfl⟩

/-- A visible three-column minor makes the corresponding honest flat syzygy
class nonzero.  Only the distinguished fourth column must be different from
the three columns of the minor. -/
theorem flatRhoThreeVector_fourColumnThreeRowCofactorRelation_ne_zero
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (w x y z : Fin 5) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hminor : flatRhoThree hflat
      (linearColumnDet3 (a x) (a y) (a z)) ≠ 0) :
    flatRhoThreeVector hflat
      (fourColumnThreeRowCofactorRelation a w x y z) ≠ 0 := by
  intro hzero
  have hw := congrFun hzero w
  change flatRhoThree hflat
      (fourColumnThreeRowCofactorRelation a w x y z w) = 0 at hw
  have hneg : flatRhoThree hflat
      (-linearColumnDet3 (a x) (a y) (a z)) = 0 := by
    simpa [fourColumnThreeRowCofactorRelation, hwx, hwy, hwz,
      hwx.symm, hwy.symm, hwz.symm] using hw
  apply hminor
  rw [map_neg] at hneg
  exact neg_eq_zero.mp hneg

/-- The exact maximal-minor syzygy gives an honest flat cubic-syzygy class.
No fiberwise kernel/base-change assertion is used here. -/
theorem flatRhoThreeVector_firstFourThreeRowCofactorRelation_mem_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (huAdm : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (hu : ∀ t : Fin 5,
      admissiblePointCubics u huAdm t =
        ∑ j : Fin 3, formMul (q j) (a t j)) :
    flatRhoThreeVector hflat (firstFourThreeRowCofactorRelation a) ∈
      flatCubicSyzygyClassSpace hflat u huAdm := by
  exact ⟨firstFourThreeRowCofactorRelation a,
    firstFourThreeRowCofactorRelation_mem_kernel
      q a (admissiblePointCubics u huAdm) hu, rfl⟩

/-- Concrete endpoint of the essential flat `(3,3)` reduction: one can choose
the Hilbert--Burch cofactor matrix so that every ordered four-column maximal-
minor vector is represented by an exact degree-three polynomial syzygy. -/
theorem exists_essentialFlat33_all_fourColumnCofactorClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    ∃ a : Fin 5 → Fin 3 → Form 1,
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ i : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 i) (a t i)) ∧
      ∀ w x y z : Fin 5,
        flatRhoThreeVector hflat
            (fourColumnThreeRowCofactorRelation a w x y z) ∈
          flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨a, ha⟩ := exists_essentialFlat33_factorCofactors
    hu hfocp h1 h2 h3
  refine ⟨a, ha, ?_⟩
  intro w x y z
  exact flatRhoThreeVector_fourColumnThreeRowCofactorRelation_mem_classSpace
    hu ell hflat
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      a ha w x y z

end TernarySextic
