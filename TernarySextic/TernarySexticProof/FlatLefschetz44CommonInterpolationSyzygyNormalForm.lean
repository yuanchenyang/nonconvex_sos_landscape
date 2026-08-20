import TernarySextic.TernarySexticProof.FlatLefschetz44CommonInterpolationCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! Normal form for degree-four relations of the common-factor
`(2,2,3)` generators. -/

/-- Aggregate the two quadratic-generator coefficients after multiplying
the five factor coordinates by linear syzygy coefficients. -/
def flat44CommonFactorPairCombination
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (s : Fin 5 → Form 1) : Fin 2 → Form 2 :=
  fun j ↦ ∑ i : Fin 5, formMul (C.pairCoefficient i j) (s i)

/-- Aggregate the complementary-cubic scalar coefficients after
multiplying by the five linear syzygy coefficients. -/
def flat44CommonFactorCubicCombination
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    {D : Flat44CommonGeneratorData lambda h2}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (s : Fin 5 → Form 1) : Form 1 :=
  ∑ i : Fin 5, C.cubicCoefficient i • s i

/-- Aggregating factor coordinates commutes with the two product maps:
an honest relation of the five factors becomes an honest mixed relation
of the three common-branch generators. -/
theorem mixedGeneratorRelationMap44Common_factorCombinations
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (s : Fin 5 → Form 1) :
    mixedGeneratorRelationMap44Common (residualFunctional B p u) h2 D
        (flat44CommonFactorPairCombination C s,
          flat44CommonFactorCubicCombination C s) =
      factorLinearSyzygyMap u hu s := by
  apply Subtype.ext
  have hcoordinates : ∀ i : Fin 5,
      u i =
        (quadraticPairProductMap
            (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
            (C.pairCoefficient i) +
          C.cubicCoefficient i • D.cubic).1 := by
    intro i
    exact congrArg Subtype.val (C.factorCoordinates i)
  simp [mixedGeneratorRelationMap44Common,
    flat44CommonFactorPairCombination,
    flat44CommonFactorCubicCombination,
    factorLinearSyzygyMap, indexedFormMulMap,
    quadraticPairProductMap, hcoordinates,
    Fin.sum_univ_five, formMul, MvPolynomial.smul_eq_C_mul]
  ring

/-- Gcd-freeness forces the linear coefficient of every mixed
degree-four relation to lie on the common-factor line. -/
theorem mixedRelation44Common_linear_mem_commonFactorLine
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda)
    (A : Fin 2 → Form 2) (s : Form 1)
    (hrel : mixedGeneratorRelationMap44Common lambda h2 D (A, s) = 0) :
    s ∈ ℝ ∙ D.ell := by
  by_contra hsNotSpan
  let pair : Fin 2 → Form 1 := ![s, D.ell]
  have hpairLI : LinearIndependent ℝ pair := by
    rw [linearIndependent_fin2]
    refine ⟨D.ell_ne_zero, ?_⟩
    intro c hc
    apply hsNotSpan
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c, hc⟩
  have hcoprime : IsRelPrime
      (homogenizeForm D.ell) (homogenizeForm s) :=
    (homogenizedLinearPair_isRelPrime hpairLI).symm
  have hdivProduct : homogenizeForm D.ell ∣
      homogenizeForm D.cubic * homogenizeForm s := by
    refine ⟨-(homogenizeForm
      (linearPairQuadraticProductMap D.cofactor A)), ?_⟩
    have h := congrArg (@homogenizeForm 4) hrel
    simp only [mixedGeneratorRelationMap44Common_apply,
      homogenizeForm_add, homogenizeForm_formMul] at h
    have hfactor :
        homogenizeForm D.ell *
              homogenizeForm
                (linearPairQuadraticProductMap D.cofactor A) +
            homogenizeForm D.cubic * homogenizeForm s = 0 := by
      calc
        homogenizeForm D.ell *
                homogenizeForm
                  (linearPairQuadraticProductMap D.cofactor A) +
              homogenizeForm D.cubic * homogenizeForm s =
            homogenizeForm (degreeTwoApolarQuadrics44 lambda h2 0) *
                homogenizeForm (A 0) +
              homogenizeForm (degreeTwoApolarQuadrics44 lambda h2 1) *
                homogenizeForm (A 1) +
              homogenizeForm D.cubic * homogenizeForm s := by
          simp [linearPairQuadraticProductMap,
            D.quadratic_factor]
          ring
        _ = 0 := by simpa using h
    calc
      homogenizeForm D.cubic * homogenizeForm s =
          -(homogenizeForm D.ell *
            homogenizeForm
              (linearPairQuadraticProductMap D.cofactor A)) := by
        linear_combination hfactor
      _ = homogenizeForm D.ell *
          -homogenizeForm
            (linearPairQuadraticProductMap D.cofactor A) := by ring
  have hdivCubic : homogenizeForm D.ell ∣ homogenizeForm D.cubic :=
    hcoprime.dvd_of_dvd_mul_right hdivProduct
  exact (flat44Common_cubic_not_dvd_factor D hnoCommon hdivCubic).elim

/-- Relative to one normalized mixed relation, every mixed degree-four
relation has a unique real multiple of the normalized column and a unique
linear multiple of the cofactor Koszul column. -/
theorem existsUnique_mixedRelation44Common_normalForm
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda)
    (A : Fin 2 → Form 2) (s : Form 1)
    (hrel : mixedGeneratorRelationMap44Common lambda h2 D (A, s) = 0) :
    ∃! z : ℝ × Form 1,
      z.1 • D.ell = s ∧
        ∀ j : Fin 2,
          A j + z.1 • R.quadraticCoefficient j =
            linearPairQuadraticKoszulMap D.cofactor z.2 j := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mixedRelation44Common_linear_mem_commonFactorLine
      lambda h2 D hnoCommon A s hrel)
  let A' : Fin 2 → Form 2 :=
    fun j ↦ A j + c • R.quadraticCoefficient j
  have hpair : (A', (0 : Form 1)) =
      (A, s) + c • (R.quadraticCoefficient, -D.ell) := by
    apply Prod.ext
    · rfl
    · change 0 = s + c • (-D.ell)
      rw [← hc]
      simp
  have hrel' : mixedGeneratorRelationMap44Common lambda h2 D
      (A', (0 : Form 1)) = 0 := by
    rw [hpair, map_add, map_smul, hrel, R.relation,
      smul_zero, add_zero]
  have hlinear : linearPairQuadraticProductMap D.cofactor A' = 0 := by
    apply formMulLeft_injective D.ell_ne_zero
    change formMul D.ell
        (linearPairQuadraticProductMap D.cofactor A') =
      formMul D.ell (0 : Form 3)
    calc
      formMul D.ell
          (linearPairQuadraticProductMap D.cofactor A') =
          formMul (degreeTwoApolarQuadrics44 lambda h2 0) (A' 0) +
            formMul (degreeTwoApolarQuadrics44 lambda h2 1) (A' 1) := by
        apply Subtype.ext
        simp [linearPairQuadraticProductMap,
          D.quadratic_factor, formMul]
        ring
      _ = 0 := by
        have h := hrel'
        rw [mixedGeneratorRelationMap44Common_apply] at h
        simpa using h
      _ = formMul D.ell (0 : Form 3) := by simp
  have hA' : A' ∈ LinearMap.ker
      (linearPairQuadraticProductMap D.cofactor) :=
    LinearMap.mem_ker.mpr hlinear
  rw [linearPairQuadraticProductMap_ker_eq_range_koszul
    D.cofactor_linearIndependent] at hA'
  obtain ⟨t, ht⟩ := hA'
  have hcoordinates : ∀ j : Fin 2,
      A j + c • R.quadraticCoefficient j =
        linearPairQuadraticKoszulMap D.cofactor t j := by
    intro j
    exact (congrFun ht j).symm
  refine ⟨(c, t), ⟨hc, hcoordinates⟩, ?_⟩
  rintro ⟨d, r⟩ hdr
  have hdc : d = c :=
    smul_left_injective ℝ D.ell_ne_zero (hdr.1.trans hc.symm)
  subst d
  have hmaps : linearPairQuadraticKoszulMap D.cofactor r =
      linearPairQuadraticKoszulMap D.cofactor t := by
    funext j
    exact (hdr.2 j).symm.trans (hcoordinates j)
  have hrt : r = t :=
    linearPairQuadraticKoszulMap_injective
      D.cofactor_linearIndependent hmaps
  subst r
  rfl

/-- Every honest global linear syzygy of the five factor cubics therefore
has a unique real normalized-column coefficient and a unique linear Koszul
coefficient. -/
theorem existsUnique_factorLinearSyzygy_commonNormalForm
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (R : Flat44CommonNormalizedRelationData
      (residualFunctional B p u) h2 D)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor
      (residualFunctional B p u))
    (s : LinearMap.ker (factorLinearSyzygyMap u hu)) :
    ∃! z : ℝ × Form 1,
      z.1 • D.ell =
          flat44CommonFactorCubicCombination C
            (s : Fin 5 → Form 1) ∧
        ∀ j : Fin 2,
          flat44CommonFactorPairCombination C
                (s : Fin 5 → Form 1) j +
              z.1 • R.quadraticCoefficient j =
            linearPairQuadraticKoszulMap D.cofactor z.2 j := by
  apply existsUnique_mixedRelation44Common_normalForm
    (residualFunctional B p u) h2 D R hnoCommon
  have hs : factorLinearSyzygyMap u hu
      (s : Fin 5 → Form 1) = 0 := LinearMap.mem_ker.mp s.2
  rw [mixedGeneratorRelationMap44Common_factorCombinations C, hs]

end TernarySextic
