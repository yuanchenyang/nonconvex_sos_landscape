import TernarySextic.TernarySexticProof.Catalecticant
import TernarySextic.TernarySexticProof.ProjectivePresentation
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Hessian-null exact syzygies

The Hessian restricted to tagged cubic directions is a positive-semidefinite
bilinear form at an SOCP.  Therefore a direction on which its quadratic form
vanishes lies in its radical.  For an exact factor syzygy the mixed Hessian
against a one-coordinate direction is precisely the residual catalecticant
pairing of that coefficient.  This packages the strictness observation used
in the rank-two and rank-three local-scheme arguments. -/

/-- Forget the degree tags on a five-tuple of cubic forms. -/
def taggedCubicDirection (v : Fin 5 → Form 3) : RankFiveVec :=
  fun i ↦ (v i).1

theorem taggedCubicDirection_admissible (v : Fin 5 → Form 3) :
    IsAdmissibleDirection (taggedCubicDirection v) := by
  intro i
  exact (v i).2

/-- The factor linearization, restricted to tagged cubic directions. -/
def taggedFactorLinearMap (u : RankFiveVec) :
    (Fin 5 → Form 3) →ₗ[ℝ] Poly where
  toFun v := A u (taggedCubicDirection v)
  map_add' v w := by
    simp [A, taggedCubicDirection, Finset.sum_add_distrib, mul_add]
  map_smul' r v := by
    simp only [taggedCubicDirection, A, Pi.smul_apply,
      Submodule.coe_smul_of_tower, Algebra.mul_smul_comm]
    exact (Finset.smul_sum).symm

/-- Sum the coordinatewise products of two tagged cubic directions. -/
def taggedCubicProductBilinMap :
    (Fin 5 → Form 3) →ₗ[ℝ] (Fin 5 → Form 3) →ₗ[ℝ] Poly :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ ∑ i : Fin 5, (v i).1 * (w i).1)
    (by
      intro v w z
      simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib,
        add_mul])
    (by
      intro r v w
      simp only [Pi.smul_apply, Submodule.coe_smul_of_tower,
        Algebra.smul_mul_assoc]
      exact (Finset.smul_sum).symm)
    (by
      intro v w z
      simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib,
        mul_add])
    (by
      intro r v w
      simp only [Pi.smul_apply, Submodule.coe_smul_of_tower,
        Algebra.mul_smul_comm]
      exact (Finset.smul_sum).symm)

/-- The symmetric bilinear form whose diagonal is the Hessian quadratic
form on tagged cubic directions. -/
def cubicHessianBilinForm
    (B : DotForm) (p : Poly) (u : RankFiveVec) :
    LinearMap.BilinForm ℝ (Fin 5 → Form 3) :=
  taggedCubicProductBilinMap.compr₂ (B.flip (residual p u)) +
    (2 : ℝ) • B.comp (taggedFactorLinearMap u) (taggedFactorLinearMap u)

@[simp] theorem cubicHessianBilinForm_apply
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (v w : Fin 5 → Form 3) :
    cubicHessianBilinForm B p u v w =
      B (∑ i : Fin 5, (v i).1 * (w i).1) (residual p u) +
        2 * B (A u (taggedCubicDirection v))
          (A u (taggedCubicDirection w)) := by
  rfl

theorem cubicHessianBilinForm_isSymm
    {B : DotForm} (hB : B.IsSymm) (p : Poly) (u : RankFiveVec) :
    (cubicHessianBilinForm B p u).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  rw [cubicHessianBilinForm_apply, cubicHessianBilinForm_apply,
    hB.eq (A u (taggedCubicDirection v))
      (A u (taggedCubicDirection w))]
  have hsum : (∑ i : Fin 5, (v i).1 * (w i).1) =
      ∑ i : Fin 5, (w i).1 * (v i).1 := by
    apply Finset.sum_congr rfl
    intro i _hi
    exact mul_comm _ _
  rw [hsum]

theorem cubicHessianBilinForm_self
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (v : Fin 5 → Form 3) :
    cubicHessianBilinForm B p u v v =
      hessianTerm B p u (taggedCubicDirection v) := by
  rw [cubicHessianBilinForm_apply]
  congr 2
  simp only [sigma, taggedCubicDirection, pow_two]

theorem cubicHessianBilinForm_nonnegative
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hsocp : IsSOCP B p u) (v : Fin 5 → Form 3) :
    0 ≤ cubicHessianBilinForm B p u v v := by
  rw [cubicHessianBilinForm_self]
  exact hsocp.2 _ (taggedCubicDirection_admissible v)

/-- An exact cubic-coefficient factor syzygy with zero residual quadratic
weight has every coefficient in the middle catalecticant kernel. -/
theorem exactSyzygy_coefficients_mem_catalecticantKernel_of_hessianNull
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hsocp : IsSOCP B p u)
    (v : Fin 5 → Form 3)
    (hA : A u (taggedCubicDirection v) = 0)
    (hnull : B (sigma (taggedCubicDirection v)) (residual p u) = 0) :
    ∀ i : Fin 5, (v i).1 ∈ catalecticantKernel B p u := by
  let H := cubicHessianBilinForm B p u
  have hHsymm : H.IsSymm := cubicHessianBilinForm_isSymm hB p u
  have hHnonneg : ∀ w, 0 ≤ H w w :=
    cubicHessianBilinForm_nonnegative hsocp
  have hHself : H v v = 0 := by
    rw [cubicHessianBilinForm_self]
    simp [hessianTerm, hA, hnull]
  have hvKer : v ∈ LinearMap.ker H :=
    (H.apply_apply_same_eq_zero_iff hHnonneg
      (LinearMap.BilinForm.isSymm_iff.mp hHsymm)).mp hHself
  intro i
  refine ⟨(v i).2, ?_⟩
  intro q hq
  let w : Fin 5 → Form 3 := Pi.single i ⟨q, hq⟩
  have hHw : H v w = 0 := by
    have hzero := LinearMap.mem_ker.mp hvKer
    exact DFunLike.congr_fun hzero w
  have hprod : (∑ j : Fin 5, (v j).1 * (w j).1) = (v i).1 * q := by
    classical
    calc
      (∑ j : Fin 5, (v j).1 * (w j).1) = (v i).1 * (w i).1 := by
        apply Finset.sum_eq_single i
        · intro j _hj hji
          simp [w, Pi.single, hji]
        · simp
      _ = (v i).1 * q := by simp [w]
  rw [show H v w =
      B (∑ j : Fin 5, (v j).1 * (w j).1) (residual p u) +
        2 * B (A u (taggedCubicDirection v))
          (A u (taggedCubicDirection w)) by
        exact cubicHessianBilinForm_apply B p u v w,
      hA, hprod] at hHw
  simpa using hHw

/-- At a symmetric SOCP, every nonzero flat class represented by an exact
cubic-coefficient syzygy has nonzero coordinate sum of squares in the flat
operator algebra.  Otherwise the exact syzygy is Hessian-null, hence all of
its coefficients are apolar and its flat class is zero. -/
theorem coefficientSumSq_ne_zero_of_nonzero_flatCubicSyzygyClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ flatCubicSyzygyClassSpace hflat u hu)
    (hcne : c ≠ 0) :
    coefficientSumSq c ≠ 0 := by
  intro hsumZero
  obtain ⟨f, hfKernel, hfRho⟩ := hc
  have hA : A u (taggedCubicDirection f) = 0 := by
    change indexedFormMulMap (admissiblePointCubics u hu) f = 0 at hfKernel
    have hval := congrArg Subtype.val hfKernel
    simpa [A, indexedFormMulMap, admissiblePointCubics,
      taggedCubicDirection, formMul] using hval
  have hnull : B (sigma (taggedCubicDirection f)) (residual p u) = 0 := by
    calc
      B (sigma (taggedCubicDirection f)) (residual p u) =
          ∑ i : Fin 5, B ((f i).1 ^ 2) (residual p u) := by
        simp [sigma, taggedCubicDirection]
      _ = ∑ i : Fin 5,
          flatOperatorTau hflat
            (flatRhoThree hflat (f i) * flatRhoThree hflat (f i)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        simpa [pow_two, residualFunctional_apply] using
          (flatOperatorTau_rhoThree_mul hflat (f i) (f i)).symm
      _ = ∑ i : Fin 5, flatOperatorTau hflat ((c i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _hi
        have hi : c i = flatRhoThree hflat (f i) := by
          simpa [flatRhoThreeVector] using (congrFun hfRho i).symm
        apply congrArg (flatOperatorTau hflat)
        rw [hi, pow_two]
        rfl
      _ = flatOperatorTau hflat (coefficientSumSq c) := by
        simp [coefficientSumSq]
      _ = 0 := by rw [hsumZero, map_zero]
  have hfK :=
    exactSyzygy_coefficients_mem_catalecticantKernel_of_hessianNull
      hB hsocp f hA hnull
  apply hcne
  funext i
  have hiZero : flatRhoThree hflat (f i) = 0 := by
    apply (flatRhoThree_eq_zero_iff hflat (f i)).2
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact hfK i
  have hi := congrFun hfRho i
  simpa [flatRhoThreeVector, hiZero] using hi.symm

end TernarySextic
