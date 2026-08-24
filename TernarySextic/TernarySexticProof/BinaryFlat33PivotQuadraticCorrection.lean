import TernarySextic.TernarySexticProof.BinaryFlat33PrincipalKernelRealization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

private theorem formMul_sub_left_pivot
    {d e : ℕ} (f g : Form d) (x : Form e) :
    formMul (f - g) x = formMul f x - formMul g x := by
  apply Subtype.ext
  simp only [formMul_val, Submodule.coe_sub]
  ring

private theorem formMul_sub_right_pivot
    {d e : ℕ} (f : Form d) (x y : Form e) :
    formMul f (x - y) = formMul f x - formMul f y := by
  apply Subtype.ext
  simp only [formMul_val, Submodule.coe_sub]
  ring

private theorem sum_mul_pivotDifferences
    {R : Type*} [CommRing R]
    (ck : R) (ci d ai : Fin 5 → R) (ak : R) :
    (∑ i : Fin 5, d i * (ck * ai i - ci i * ak)) =
      ck * (∑ i : Fin 5, d i * ai i) -
        (∑ i : Fin 5, ci i * d i) * ak := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-! # Scalar-pivot reduction of the binary `(3,3)` lifting problem

If `c k ≠ 0`, replace the quadratic cofactor row by
`q i = c k • a i - c i • a k`.  An algebra-valued relation of the original
quadratic--scalar matrix becomes a relation of this single quadratic row.
An honest cubic-coefficient relation of the `q i` converts explicitly back
to an honest syzygy of the original complete-intersection cubics.
-/

/-- The one-row quadratic relation map over the flat operator algebra. -/
def flatQuadraticRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (q : Fin 5 → Form 2) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[FlatOperatorAlgebra hflat]
      FlatOperatorAlgebra hflat where
  toFun d := ∑ i : Fin 5, d i * flatRhoTwo hflat (q i)
  map_add' d e := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r d := by
    change (∑ i : Fin 5, (r * d i) * flatRhoTwo hflat (q i)) =
      r * ∑ i : Fin 5, d i * flatRhoTwo hflat (q i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

@[simp] theorem flatQuadraticRelationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (q : Fin 5 → Form 2)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    flatQuadraticRelationMap q d =
      ∑ i : Fin 5, d i * flatRhoTwo hflat (q i) := rfl

/-- Honest degree-three realization of every flat relation of one quadratic
row. -/
def FlatQuadraticKernelIsHonestlyRealized
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) : Prop :=
  ∀ d : Fin 5 → FlatOperatorAlgebra hflat,
    d ∈ LinearMap.ker (flatQuadraticRelationMap q) →
      ∃ v : Fin 5 → Form 3,
        indexedFormMulMap (b := 3) q v = 0 ∧
          flatRhoThreeVector hflat v = d

/-- The explicit degree-five correction/divisibility statement.  Whenever
the quadratic product of cubic coefficients vanishes in the flat algebra,
it can be reproduced using coefficient cubics vanishing on the flat scheme.
Subtracting that correction leaves an exact polynomial relation. -/
def HasFlatQuadraticDegreeFiveCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) : Prop :=
  ∀ v : Fin 5 → Form 3,
    (∑ i : Fin 5,
      flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)) = 0 →
      ∃ z : Fin 5 → Form 3,
        flatRhoThreeVector hflat z = 0 ∧
          indexedFormMulMap (b := 3) q z =
            indexedFormMulMap (b := 3) q v

/-- Degree-five correction implies honest realization of the entire
one-row quadratic kernel. -/
theorem flatQuadraticKernelIsHonestlyRealized_of_degreeFiveCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2)
    (hcorrect : HasFlatQuadraticDegreeFiveCorrection hflat q) :
    FlatQuadraticKernelIsHonestlyRealized hflat q := by
  intro d hd
  choose v hv using fun i : Fin 5 ↦ flatRhoThree_surjective hflat (d i)
  have hvRho : flatRhoThreeVector hflat v = d := by
    funext i
    exact hv i
  have hflatRelation : (∑ i : Fin 5,
      flatRhoThree hflat (v i) * flatRhoTwo hflat (q i)) = 0 := by
    have hd' := LinearMap.mem_ker.mp hd
    rw [flatQuadraticRelationMap_apply, ← hvRho] at hd'
    exact hd'
  obtain ⟨z, hzRho, hzProduct⟩ := hcorrect v hflatRelation
  refine ⟨v - z, ?_, ?_⟩
  · rw [map_sub, hzProduct, sub_self]
  · rw [map_sub, hvRho, hzRho, sub_zero]

/-- Quadratic cofactors after eliminating the nonzero scalar pivot. -/
def flat33ScalarPivotQuadrics
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5) :
    Fin 5 → Form 2 :=
  fun i ↦ c k • a i - c i • a k

/-- Every two-row cofactor-kernel vector is a relation of the pivot
quadratic row. -/
theorem scalarPivotVector_mem_flatQuadraticKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) (k : Fin 5)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c)) :
    d ∈ LinearMap.ker
      (flatQuadraticRelationMap (flat33ScalarPivotQuadrics a c k)) := by
  letI : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  rw [LinearMap.mem_ker]
  have hdRows := LinearMap.mem_ker.mp hd
  have hdQuad := congrFun hdRows 0
  have hdScalar := congrFun hdRows 1
  change (∑ i : Fin 5, d i * flatRhoTwo hflat (a i)) = 0 at hdQuad
  change (∑ i : Fin 5, d i * flatRhoOne hflat (c i • ell)) = 0 at hdScalar
  have hdScalar' : (∑ i : Fin 5,
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * d i) = 0 := by
    simpa only [map_smul, flatRhoOne_ell, Algebra.smul_def,
      mul_one, mul_comm] using hdScalar
  simp only [flatQuadraticRelationMap_apply, flat33ScalarPivotQuadrics,
    map_sub, map_smul, Algebra.smul_def]
  calc
    (∑ i : Fin 5,
      d i * (algebraMap ℝ (FlatOperatorAlgebra hflat) (c k) *
            flatRhoTwo hflat (a i) -
          algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) *
            flatRhoTwo hflat (a k))) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c k) *
          (∑ i : Fin 5, d i * flatRhoTwo hflat (a i)) -
        (∑ i : Fin 5,
          algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) * d i) *
            flatRhoTwo hflat (a k) := by
      exact sum_mul_pivotDifferences
        (algebraMap ℝ (FlatOperatorAlgebra hflat) (c k))
        (fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (c i))
        d (fun i ↦ flatRhoTwo hflat (a i))
        (flatRhoTwo hflat (a k))
    _ = 0 := by
      rw [hdQuad, hdScalar']
      exact sub_eq_zero.mpr ((mul_zero _).trans (zero_mul _).symm)

/-- A single lifted relation of the pivot quadrics converts explicitly to a
cubic syzygy of the original complete-intersection factors without changing
its flat coefficient vector.  This pointwise form is the one needed for the
socle-selected argument: no realization statement for the rest of the
cofactor kernel is assumed. -/
theorem exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (huEq : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : d ∈ LinearMap.ker (flat33CofactorRelationMap a c))
    (w : Fin 5 → Form 3)
    (hwRelation : indexedFormMulMap (b := 3)
      (flat33ScalarPivotQuadrics a c k) w = 0)
    (hwRho : flatRhoThreeVector hflat w = d) :
    ∃ v : Fin 5 → Form 3,
      v ∈ LinearMap.ker
          (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
        flatRhoThreeVector hflat v = d := by
  let scalarSum : Form 3 := ∑ i : Fin 5, c i • w i
  let scalarCorrection : Form 3 := (c k)⁻¹ • scalarSum
  let v : Fin 5 → Form 3 := fun i ↦
    w i - (Pi.single k scalarCorrection : Fin 5 → Form 3) i
  refine ⟨v, ?_, ?_⟩
  · change indexedFormMulMap (admissiblePointCubics u hu) v = 0
    rw [indexedFormMulMap_apply]
    have hq : (∑ i : Fin 5,
        formMul (flat33ScalarPivotQuadrics a c k i) (w i)) = 0 := by
      simpa only [indexedFormMulMap_apply] using hwRelation
    classical
    dsimp only [v]
    simp_rw [formMul_sub_right_pivot]
    rw [Finset.sum_sub_distrib]
    have hsingleCorrection : (∑ i : Fin 5,
        formMul (admissiblePointCubics u hu i)
          ((Pi.single k scalarCorrection : Fin 5 → Form 3) i)) =
        formMul (admissiblePointCubics u hu k) scalarCorrection := by
      rw [Fintype.sum_eq_single k]
      · rw [Pi.single_eq_same]
      · intro i hik
        rw [Pi.single_eq_of_ne hik]
        exact formMul_zero_right _
    rw [hsingleCorrection]
    simp_rw [huEq, formMul_add_left, formMul_smul_left]
    apply Subtype.ext
    have hqVal := congrArg Subtype.val hq
    simp only [flat33ScalarPivotQuadrics, formMul_sub_left_pivot,
      formMul_smul_left, Submodule.coe_sum, Submodule.coe_zero,
      Submodule.coe_sub, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul] at hqVal ⊢
    dsimp [scalarSum] at hqVal ⊢
    simp only [MvPolynomial.smul_eq_C_mul] at hqVal ⊢
    dsimp [scalarCorrection, scalarSum] at ⊢
    simp only [MvPolynomial.smul_eq_C_mul] at ⊢
    have hckInv : (c k)⁻¹ * c k = 1 := inv_mul_cancel₀ hk
    have hCkInv : (MvPolynomial.C (c k)⁻¹ : Poly) *
        MvPolynomial.C (c k) = 1 := by
      rw [← map_mul, hckInv, map_one]
    have hqVal' : (∑ x : Fin 5,
        (MvPolynomial.C (c k) * (a x).1 * (w x).1 -
          MvPolynomial.C (c x) * (a k).1 * (w x).1)) = 0 := by
      simpa only [mul_assoc] using hqVal
    have hscalarSumVal : scalarSum.1 =
        ∑ i : Fin 5, MvPolynomial.C (c i) * (w i).1 := by
      dsimp [scalarSum]
      simp only [Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul]
    rw [hscalarSumVal]
    calc
      _ = MvPolynomial.C (c k)⁻¹ * e.1 *
          (∑ x : Fin 5,
            (MvPolynomial.C (c k) * (a x).1 * (w x).1 -
              MvPolynomial.C (c x) * (a k).1 * (w x).1)) := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _hi
        linear_combination
          -(e.1 * (a i).1 * (w i).1 +
            MvPolynomial.C (c i) * g.1 * (w i).1) * hCkInv
      _ = 0 := by
        have hz := congrArg
          (fun t : Poly => MvPolynomial.C (c k)⁻¹ * e.1 * t) hqVal'
        simpa only [mul_zero] using hz
  · funext i
    change flatRhoThree hflat (v i) = d i
    dsimp only [v]
    rw [map_sub]
    have hwi := congrFun hwRho i
    change flatRhoThree hflat (w i) = d i at hwi
    by_cases hik : i = k
    · subst i
      rw [Pi.single_eq_same]
      dsimp only [scalarCorrection]
      rw [map_smul]
      have hdRows := LinearMap.mem_ker.mp hd
      have hdScalar := congrFun hdRows 1
      change (∑ j : Fin 5,
        d j * flatRhoOne hflat (c j • ell)) = 0 at hdScalar
      have hdScalar' : (∑ j : Fin 5,
          algebraMap ℝ (FlatOperatorAlgebra hflat) (c j) * d j) = 0 := by
        simpa only [map_smul, flatRhoOne_ell, Algebra.smul_def,
          mul_one, mul_comm] using hdScalar
      have hdScalarSmul : (∑ j : Fin 5, c j • d j) = 0 := by
        simpa only [Algebra.smul_def] using hdScalar'
      simp only [scalarSum, map_sum, map_smul]
      rw [hwi]
      have hwAll : ∀ j : Fin 5,
          flatRhoThree hflat (w j) = d j := by
        intro j
        exact congrFun hwRho j
      simp_rw [hwAll]
      rw [hdScalarSmul, smul_zero, sub_zero]
    · rw [Pi.single_eq_of_ne hik]
      simp only [map_zero, sub_zero]
      exact hwi

/-- Honest realization of every pivot-quadratic relation therefore realizes
the whole two-row cofactor kernel.  This is the bundled consequence of the
pointwise conversion above. -/
theorem flat33CofactorKernelIsHonestlyRealized_of_scalarPivot
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (huEq : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k : Fin 5) (hk : c k ≠ 0)
    (hlift : FlatQuadraticKernelIsHonestlyRealized hflat
      (flat33ScalarPivotQuadrics a c k)) :
    Flat33CofactorKernelIsHonestlyRealized hu ell hflat a c := by
  intro d hd
  have hd' : d ∈ LinearMap.ker
      (flatQuadraticRelationMap (flat33ScalarPivotQuadrics a c k)) :=
    scalarPivotVector_mem_flatQuadraticKernel a c k d hd
  obtain ⟨w, hwRelation, hwRho⟩ := hlift d hd'
  exact exists_flat33CofactorCubicSyzygy_of_scalarPivotRelation
    hu ell hflat e g a c huEq k hk d hd w hwRelation hwRho

end TernarySextic
