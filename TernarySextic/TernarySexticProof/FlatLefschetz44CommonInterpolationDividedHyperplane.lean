import TernarySextic.TernarySexticProof.FlatLefschetz44CommonInterpolationSyzygyNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! The four-dimensional hyperplane of common-factor cubics.

The complementary-cubic coefficient row cuts out a hyperplane in the
five-dimensional scalar coefficient space.  On this hyperplane the
complementary cubic cancels, so the corresponding factor combination is
divisible by the common quadratic factor.  Linear independence of the five
factor cubics makes the resulting divided-quadratic map injective. -/

/-- Contract scalar factor coefficients with the complementary-cubic row. -/
def flat44CommonScalarCubicCoefficientMap
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun r := ∑ i : Fin 5, r i * C.cubicCoefficient i
  map_add' := by
    intro r s
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a r
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

@[simp] theorem flat44CommonScalarCubicCoefficientMap_apply
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) (r : Fin 5 → ℝ) :
    flat44CommonScalarCubicCoefficientMap C r =
      ∑ i : Fin 5, r i * C.cubicCoefficient i := rfl

/-- Aggregate the two linear cofactor coordinates with scalar weights. -/
def flat44CommonScalarPairCombinationMap
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → Form 1) where
  toFun r := fun j ↦ ∑ i : Fin 5, r i • C.pairCoefficient i j
  map_add' := by
    intro r s
    funext j
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a r
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum,
      RingHom.id_apply]

@[simp] theorem flat44CommonScalarPairCombinationMap_apply
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (r : Fin 5 → ℝ) (j : Fin 2) :
    flat44CommonScalarPairCombinationMap C r j =
      ∑ i : Fin 5, r i • C.pairCoefficient i j := rfl

/-- After the complementary cubic cancels, divide the scalar factor
combination by the common quadratic factor. -/
def flat44CommonDividedQuadraticMap
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    (Fin 5 → ℝ) →ₗ[ℝ] Form 2 :=
  (linearPairProductMap D.cofactor).comp
    (flat44CommonScalarPairCombinationMap C)

/-- A scalar combination in the kernel of the complementary-cubic row is
the common factor times its divided quadratic. -/
theorem flat44Common_scalarCombination_eq_factor_mul_dividedQuadratic
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (r : Fin 5 → ℝ)
    (hr : r ∈ LinearMap.ker (flat44CommonScalarCubicCoefficientMap C)) :
    ∑ i : Fin 5, r i • admissiblePointCubics u hu i =
      formMul D.ell (flat44CommonDividedQuadraticMap C r) := by
  apply Subtype.ext
  have hc : ∑ i : Fin 5, r i * C.cubicCoefficient i = 0 :=
    LinearMap.mem_ker.mp hr
  have hcoordinates : ∀ i : Fin 5,
      admissiblePointCubics u hu i =
        quadraticPairProductMap
            (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
            (C.pairCoefficient i) +
          C.cubicCoefficient i • D.cubic := C.factorCoordinates
  calc
    (∑ i : Fin 5, r i • admissiblePointCubics u hu i).1 =
        (∑ i : Fin 5,
          r i •
            (quadraticPairProductMap
                (degreeTwoApolarQuadrics44
                  (residualFunctional B p u) h2)
                (C.pairCoefficient i) +
              C.cubicCoefficient i • D.cubic)).1 := by
      apply congrArg Subtype.val
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hcoordinates i]
    _ =
        ((∑ i : Fin 5,
            r i • quadraticPairProductMap
              (degreeTwoApolarQuadrics44
                (residualFunctional B p u) h2)
              (C.pairCoefficient i)) +
          (∑ i : Fin 5, r i * C.cubicCoefficient i) • D.cubic).1 := by
      apply congrArg Subtype.val
      simp only [smul_add, smul_smul, Finset.sum_add_distrib,
        Finset.sum_smul]
    _ =
        (∑ i : Fin 5,
          r i • quadraticPairProductMap
            (degreeTwoApolarQuadrics44
              (residualFunctional B p u) h2)
            (C.pairCoefficient i)).1 := by rw [hc]; simp
    _ =
        (quadraticPairProductMap
          (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
          (flat44CommonScalarPairCombinationMap C r)).1 := by
      apply congrArg Subtype.val
      change (∑ i : Fin 5,
          r i • quadraticPairProductMap
            (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
            (C.pairCoefficient i)) =
        quadraticPairProductMap
          (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
          (∑ i : Fin 5, r i • C.pairCoefficient i)
      rw [map_sum]
      simp only [map_smul]
    _ =
        (formMul D.ell (flat44CommonDividedQuadraticMap C r)).1 := by
      simp [flat44CommonDividedQuadraticMap,
        flat44CommonScalarPairCombinationMap,
        linearPairProductMap, quadraticPairProductMap,
        D.quadratic_factor, Fin.sum_univ_five, formMul]
      ring

/-- Restriction of the divided-quadratic map to the four-dimensional scalar
coefficient hyperplane. -/
def flat44CommonDividedQuadraticKernelMap
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    LinearMap.ker (flat44CommonScalarCubicCoefficientMap C) →ₗ[ℝ] Form 2 :=
  (flat44CommonDividedQuadraticMap C).domRestrict
    (LinearMap.ker (flat44CommonScalarCubicCoefficientMap C))

/-- The divided quadrics retain all scalar factor coordinates. -/
theorem flat44CommonDividedQuadraticKernelMap_injective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    (huLI : LinearIndependent ℝ u)
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu) :
    Function.Injective (flat44CommonDividedQuadraticKernelMap C) := by
  intro r s hrs
  apply Subtype.ext
  have hrsKernel : (r : Fin 5 → ℝ) - s ∈
      LinearMap.ker (flat44CommonScalarCubicCoefficientMap C) := by
    exact (LinearMap.ker (flat44CommonScalarCubicCoefficientMap C)).sub_mem
      r.2 s.2
  have hsum : ∑ i : Fin 5,
      ((r : Fin 5 → ℝ) - s) i • admissiblePointCubics u hu i = 0 := by
    rw [flat44Common_scalarCombination_eq_factor_mul_dividedQuadratic
      C ((r : Fin 5 → ℝ) - s) hrsKernel]
    have hdiv : flat44CommonDividedQuadraticMap C
        ((r : Fin 5 → ℝ) - s) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hrs
    rw [hdiv]
    simp
  have hcoeff := Fintype.linearIndependent_iff.mp
    (admissiblePointCubics_linearIndependent hu huLI)
    ((r : Fin 5 → ℝ) - s) hsum
  funext i
  exact sub_eq_zero.mp (hcoeff i)

/-- Gcd-freeness makes the complementary-cubic row onto. -/
theorem flat44CommonScalarCubicCoefficientMap_surjective
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    Function.Surjective (flat44CommonScalarCubicCoefficientMap C) := by
  have hc := C.cubicCoefficient_ne_zero hgcdFree
  have hexists : ∃ i : Fin 5, C.cubicCoefficient i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hc
    funext i
    exact hzero i
  obtain ⟨i, hi⟩ := hexists
  intro y
  let r : Fin 5 → ℝ := Pi.single i (y / C.cubicCoefficient i)
  refine ⟨r, ?_⟩
  rw [flat44CommonScalarCubicCoefficientMap_apply,
    Fintype.sum_eq_single i]
  · change ((Pi.single i (y / C.cubicCoefficient i) : Fin 5 → ℝ) i) *
      C.cubicCoefficient i = y
    rw [Pi.single_eq_same, div_mul_cancel₀ y hi]
  · intro j hji
    change ((Pi.single i (y / C.cubicCoefficient i) : Fin 5 → ℝ) j) *
      C.cubicCoefficient j = 0
    rw [Pi.single_eq_of_ne hji, zero_mul]

/-- The scalar coefficient kernel has dimension four. -/
theorem finrank_flat44CommonScalarCubicCoefficientKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    Module.finrank ℝ
      (LinearMap.ker (flat44CommonScalarCubicCoefficientMap C)) = 4 := by
  let T := flat44CommonScalarCubicCoefficientMap C
  have hsurj : Function.Surjective T :=
    flat44CommonScalarCubicCoefficientMap_surjective C hgcdFree
  have hrange : Module.finrank ℝ (LinearMap.range T) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact Module.finrank_self ℝ
  have hnullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → ℝ) = 5 := by
    rw [Module.finrank_pi_fintype]
    simp
  have hnullity' : 1 + Module.finrank ℝ (LinearMap.ker T) = 5 := by
    simpa only [hrange, hdomain] using hnullity
  change Module.finrank ℝ (LinearMap.ker T) = 4
  omega

/-- Hence the divided quadrics form a four-dimensional subspace. -/
theorem finrank_range_flat44CommonDividedQuadraticKernelMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    (huLI : LinearIndependent ℝ u)
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    Module.finrank ℝ
      (LinearMap.range (flat44CommonDividedQuadraticKernelMap C)) = 4 := by
  rw [LinearMap.finrank_range_of_inj
    (flat44CommonDividedQuadraticKernelMap_injective huLI C),
    finrank_flat44CommonScalarCubicCoefficientKernel C hgcdFree]

end TernarySextic
