import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIQuarticFactor
import TernarySextic.TernarySexticProof.BinaryFlat33PivotQuadraticCorrection
import TernarySextic.TernarySexticProof.NonrealHomogeneousChart
import TernarySextic.TernarySexticProof.BinaryPointIdealCubicPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section

namespace TernarySextic

/-! # Homogeneous evaluation in the flat operator algebra

The maps `flatRhoOne`, `flatRhoTwo`, and `flatRhoThree` are the first three
pieces of one homogeneous polynomial evaluation.  Making that evaluation
available in degree five isolates the exact algebraic statement required by
the canonical binary obstruction calculation.
-/

/-- Evaluation of a tagged degree-`d` form at the three degree-one flat
operators. -/
def flatHomogeneousEvaluation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (d : ℕ) :
    Form d →ₗ[ℝ] FlatOperatorAlgebra hflat where
  toFun f := MvPolynomial.eval₂Hom
    (algebraMap ℝ (FlatOperatorAlgebra hflat))
    (fun i : Fin 3 ↦ flatRhoOne hflat (taggedStandardLinearFamily i))
    (homogenizeForm f)
  map_add' f g := by
    rw [homogenizeForm_add, map_add]
  map_smul' r f := by
    rw [homogenizeForm_smul]
    simp only [map_mul, MvPolynomial.eval₂Hom_C, RingHom.id_apply,
      Algebra.smul_def]
    rfl

@[simp] theorem flatHomogeneousEvaluation_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (d : ℕ) (f : Form d) :
    flatHomogeneousEvaluation hflat d f =
      MvPolynomial.eval₂Hom
        (algebraMap ℝ (FlatOperatorAlgebra hflat))
        (fun i : Fin 3 ↦ flatRhoOne hflat (taggedStandardLinearFamily i))
        (homogenizeForm f) := rfl

@[simp] theorem flatHomogeneousEvaluation_formMul
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    {a b : ℕ} (f : Form a) (g : Form b) :
    flatHomogeneousEvaluation hflat (a + b) (formMul f g) =
      flatHomogeneousEvaluation hflat a f *
        flatHomogeneousEvaluation hflat b g := by
  simp [flatHomogeneousEvaluation, homogenizeForm_formMul]

theorem flatHomogeneousEvaluation_one_eq_flatRhoOne
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatHomogeneousEvaluation hflat 1 = flatRhoOne hflat := by
  apply (taggedStandardLinearBasis).ext
  intro i
  simp [flatHomogeneousEvaluation]

@[simp] theorem flatHomogeneousEvaluation_one
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f : Form 1) :
    flatHomogeneousEvaluation hflat 1 f = flatRhoOne hflat f := by
  rw [flatHomogeneousEvaluation_one_eq_flatRhoOne]

theorem flatHomogeneousEvaluation_two_eq_flatRhoTwo
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatHomogeneousEvaluation hflat 2 = flatRhoTwo hflat := by
  apply LinearMap.ext
  intro q
  have hq : q ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 1)) := by
    rw [submoduleProduct_top_linears_eq_top]
    exact Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem q hq =>
      obtain ⟨xy, rfl⟩ := hq
      change flatHomogeneousEvaluation hflat 2
          (formMul (xy.1 : Form 1) (xy.2 : Form 1)) =
        flatRhoTwo hflat (formMul (xy.1 : Form 1) (xy.2 : Form 1))
      calc
        _ = flatHomogeneousEvaluation hflat 1 (xy.1 : Form 1) *
            flatHomogeneousEvaluation hflat 1 (xy.2 : Form 1) :=
          flatHomogeneousEvaluation_formMul hflat
            (xy.1 : Form 1) (xy.2 : Form 1)
        _ = flatRhoOne hflat (xy.1 : Form 1) *
            flatRhoOne hflat (xy.2 : Form 1) := by
          rw [flatHomogeneousEvaluation_one,
            flatHomogeneousEvaluation_one]
        _ = _ := (flatRhoTwo_formMul hflat
          (xy.1 : Form 1) (xy.2 : Form 1)).symm
  | zero => simp only [map_zero]
  | add x y _hx _hy hx hy => simpa using congrArg₂ (.+.) hx hy
  | smul r x _hx hx => simpa using congrArg (fun z ↦ r • z) hx

@[simp] theorem flatHomogeneousEvaluation_two
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (q : Form 2) :
    flatHomogeneousEvaluation hflat 2 q = flatRhoTwo hflat q := by
  rw [flatHomogeneousEvaluation_two_eq_flatRhoTwo]

theorem flatHomogeneousEvaluation_three_eq_flatRhoThree
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatHomogeneousEvaluation hflat 3 = flatRhoThree hflat := by
  apply LinearMap.ext
  intro f
  have hf : f ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 2)) := by
    rw [submoduleProduct_top_linear_quadratic_eq_top]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨xq, rfl⟩ := hf
      change flatHomogeneousEvaluation hflat 3
          (formMul (xq.1 : Form 1) (xq.2 : Form 2)) =
        flatRhoThree hflat (formMul (xq.1 : Form 1) (xq.2 : Form 2))
      rw [show formMul (xq.1 : Form 1) (xq.2 : Form 2) =
          formMul (xq.2 : Form 2) (xq.1 : Form 1) by
        apply Subtype.ext
        simp [formMul, mul_comm]]
      calc
        _ = flatHomogeneousEvaluation hflat 2 (xq.2 : Form 2) *
            flatHomogeneousEvaluation hflat 1 (xq.1 : Form 1) :=
          flatHomogeneousEvaluation_formMul hflat
            (xq.2 : Form 2) (xq.1 : Form 1)
        _ = flatRhoTwo hflat (xq.2 : Form 2) *
            flatRhoOne hflat (xq.1 : Form 1) := by
          rw [flatHomogeneousEvaluation_two,
            flatHomogeneousEvaluation_one]
        _ = _ := (flatRhoThree_formMul hflat
          (xq.2 : Form 2) (xq.1 : Form 1)).symm
  | zero => simp only [map_zero]
  | add x y _hx _hy hx hy => simpa using congrArg₂ (.+.) hx hy
  | smul r x _hx hx => simpa using congrArg (fun z ↦ r • z) hx

@[simp] theorem flatHomogeneousEvaluation_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (f : Form 3) :
    flatHomogeneousEvaluation hflat 3 f = flatRhoThree hflat f := by
  rw [flatHomogeneousEvaluation_three_eq_flatRhoThree]

/-- The degree-five pivot product evaluates to the quadratic-row value.
This is the exact bridge from the cofactor relation to the homogeneous
complete-intersection ideal. -/
theorem flatHomogeneousEvaluation_indexedFormMul_three_two
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 2) (v : Fin 5 → Form 3) :
    flatHomogeneousEvaluation hflat 5
        (indexedFormMulMap (b := 3) q v) =
      ∑ i : Fin 5, flatRhoTwo hflat (q i) * flatRhoThree hflat (v i) := by
  rw [indexedFormMulMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  change flatHomogeneousEvaluation hflat (2 + 3)
      (formMul (q i) (v i)) = _
  rw [flatHomogeneousEvaluation_formMul,
    flatHomogeneousEvaluation_two, flatHomogeneousEvaluation_three]

private theorem homogenizeForm_ne_zero_degreeFiveEvaluation
    {d : ℕ} {f : Form d} (hf : f ≠ 0) :
    homogenizeForm f ≠ 0 := by
  intro hzero
  exact hf (homogenizeForm_injective d (by simpa using hzero))

private theorem homogenizedLinear_prime_degreeFiveEvaluation
    {e : Form 1} (he : e ≠ 0) : Prime (homogenizeForm e) := by
  rw [← irreducible_iff_prime]
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (homogenizeForm_isHomogeneous e).totalDegree
      (homogenizeForm_ne_zero_degreeFiveEvaluation he)
  · intro x hx
    obtain ⟨i, hi⟩ := MvPolynomial.exists_coeff_ne_zero
      (homogenizeForm_ne_zero_degreeFiveEvaluation he)
    obtain ⟨y, hy⟩ := hx i
    have hxne : x ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hy
      exact hi hy
    exact isUnit_iff_ne_zero.mpr hxne

private theorem canonicalCI_cubic_generator_not_linearMultiple
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    ¬ ∃ q : Form 2, g = formMul e q := by
  intro hdiv
  obtain ⟨q, hq⟩ := hdiv
  let E3 : Submodule ℝ (Form 3) :=
    submoduleProduct (ℝ ∙ e) (⊤ : Submodule ℝ (Form 2))
  have hgE : g ∈ E3 := by
    rw [hq]
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self e) Submodule.mem_top
  have hKle : LinearMap.ker (flatRhoThree hflat) ≤ E3 := by
    rw [hK]
    unfold binaryFlat33CompleteIntersectionCubicSpace
    apply sup_le le_rfl
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact E3.smul_mem r hgE
  have hKdim : Module.finrank ℝ (LinearMap.ker (flatRhoThree hflat)) = 7 := by
    have hranknull := (flatRhoThree hflat).finrank_range_add_finrank_ker
    have hrange : LinearMap.range (flatRhoThree hflat) = ⊤ :=
      LinearMap.range_eq_top.mpr (flatRhoThree_surjective hflat)
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (flatRhoThree hflat)) = 3 := by
      rw [hrange, finrank_top, finrank_flatOperatorAlgebra hflat, h2]
    have heq : 3 + Module.finrank ℝ
        (LinearMap.ker (flatRhoThree hflat)) = 10 := by
      calc
        _ = Module.finrank ℝ (LinearMap.range (flatRhoThree hflat)) +
            Module.finrank ℝ (LinearMap.ker (flatRhoThree hflat)) := by
          rw [hrangeDim]
        _ = Module.finrank ℝ (Form 3) := hranknull
        _ = 10 := finrank_form_three
    omega
  have hEdim : Module.finrank ℝ E3 = 6 := by
    rw [show E3 = LinearMap.range (formMulLeft (b := 2) e) by
      exact submoduleProduct_span_singleton_top_eq_range e]
    calc
      Module.finrank ℝ (LinearMap.range (formMulLeft (b := 2) e)) =
          Module.finrank ℝ (Form 2) := finrank_range_formMulLeft he
      _ = 6 := finrank_form_two
  have := Submodule.finrank_mono hKle
  rw [hKdim, hEdim] at this
  omega

private theorem canonicalCI_degreeFive_blocks_inf
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    fixedLinearDegreeFiveBlock e ⊓ fixedCubicDegreeFiveBlock g =
      LinearMap.range (formMulLeft (b := 1) (formMul e g)) := by
  let Z := fixedLinearDegreeFiveBlock e
  let Q := fixedCubicDegreeFiveBlock g
  let R : Submodule ℝ (Form 5) :=
    LinearMap.range (formMulLeft (b := 1) (formMul e g))
  have heg : formMul e g ≠ 0 := by
    intro hzero
    exact hg (formMulLeft_injective he (by simpa using hzero))
  have hnot : ¬ homogenizeForm e ∣ homogenizeForm g := by
    intro hdvd
    obtain ⟨q, hq⟩ := exists_quadraticFactor_of_homogenize_dvd
      e he g hdvd
    exact canonicalCI_cubic_generator_not_linearMultiple
      hflat h2 e g he hK ⟨q, hq⟩
  have hprime := homogenizedLinear_prime_degreeFiveEvaluation he
  apply le_antisymm
  · rintro x ⟨hxZ, hxQ⟩
    obtain ⟨F, hF⟩ := hxZ
    obtain ⟨H, hH⟩ := hxQ
    change formMul e F = x at hF
    change formMul g H = x at hH
    have hpoly : homogenizeForm e * homogenizeForm F =
        homogenizeForm g * homogenizeForm H := by
      have hx := congrArg homogenizeForm (hF.trans hH.symm)
      simpa only [homogenizeForm_formMul] using hx
    have hdvdProd : homogenizeForm e ∣
        homogenizeForm g * homogenizeForm H :=
      ⟨homogenizeForm F, hpoly.symm⟩
    have hdvdH : homogenizeForm e ∣ homogenizeForm H :=
      (hprime.dvd_mul.mp hdvdProd).resolve_left hnot
    obtain ⟨l, hl⟩ := exists_linearFactor_of_homogenize_dvd
      e he H hdvdH
    refine ⟨l, ?_⟩
    rw [← hH, hl]
    apply Subtype.ext
    change (e.1 * g.1) * l.1 = g.1 * (e.1 * l.1)
    ring
  · rintro x ⟨l, rfl⟩
    constructor
    · refine ⟨formMul g l, ?_⟩
      change formMul e (formMul g l) = formMul (formMul e g) l
      apply Subtype.ext
      change e.1 * (g.1 * l.1) = (e.1 * g.1) * l.1
      ring
    · refine ⟨formMul e l, ?_⟩
      change formMul g (formMul e l) = formMul (formMul e g) l
      apply Subtype.ext
      change g.1 * (e.1 * l.1) = (e.1 * g.1) * l.1
      ring

/-- The canonical degree-five complete-intersection block has dimension
exactly eighteen. -/
theorem finrank_canonicalCI_degreeFive_blocks
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    Module.finrank ℝ
      ↑(fixedLinearDegreeFiveBlock e ⊔ fixedCubicDegreeFiveBlock g) = 18 := by
  let Z := fixedLinearDegreeFiveBlock e
  let Q := fixedCubicDegreeFiveBlock g
  let R : Submodule ℝ (Form 5) :=
    LinearMap.range (formMulLeft (b := 1) (formMul e g))
  have heg : formMul e g ≠ 0 := by
    intro hzero
    exact hg (formMulLeft_injective he (by simpa using hzero))
  have hZ : Module.finrank ℝ Z = 15 := by
    change Module.finrank ℝ
      (LinearMap.range (formMulLeft (b := 4) e)) = 15
    rw [finrank_range_formMulLeft he, finrank_form_four]
  have hQ : Module.finrank ℝ Q = 6 := by
    change Module.finrank ℝ
      (LinearMap.range (formMulLeft (b := 2) g)) = 6
    rw [finrank_range_formMulLeft hg, finrank_form_two]
  have hR : Module.finrank ℝ R = 3 := by
    change Module.finrank ℝ
      (LinearMap.range (formMulLeft (b := 1) (formMul e g))) = 3
    rw [finrank_range_formMulLeft heg, finrank_form_one]
  have hinf : Z ⊓ Q = R :=
    canonicalCI_degreeFive_blocks_inf hflat h2 e g he hg hK
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Z Q
  have hinfDim : Module.finrank ℝ ↑(Z ⊓ Q) = 3 := by
    rw [hinf]
    exact hR
  have heq : Module.finrank ℝ ↑(Z ⊔ Q) + 3 = 15 + 6 := by
    calc
      _ = Module.finrank ℝ ↑(Z ⊔ Q) +
          Module.finrank ℝ ↑(Z ⊓ Q) := by rw [hinfDim]
      _ = Module.finrank ℝ Z + Module.finrank ℝ Q := hgrass
      _ = 15 + 6 := by rw [hZ, hQ]
  change Module.finrank ℝ ↑(Z ⊔ Q) = 18
  omega

private theorem flatHomogeneousEvaluation_five_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatHomogeneousEvaluation hflat 5) := by
  intro r
  obtain ⟨f, hf⟩ := flatRhoThree_surjective hflat r
  refine ⟨formMul f (formMul ell ell), ?_⟩
  change flatHomogeneousEvaluation hflat (3 + 2)
      (formMul f (formMul ell ell)) = r
  rw [flatHomogeneousEvaluation_formMul,
    flatHomogeneousEvaluation_three, flatHomogeneousEvaluation_two,
    flatRhoTwo_formMul, flatRhoOne_ell]
  simpa only [mul_one] using hf

/-- The degree-five kernel of flat homogeneous evaluation is exactly the
degree-five piece `e*S₄ + g*S₂` of the canonical `(1,3)` complete
intersection.  The range formulation gives explicit decomposition witnesses
immediately. -/
theorem ker_flatHomogeneousEvaluation_five_eq_canonicalCI
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    LinearMap.ker (flatHomogeneousEvaluation hflat 5) =
      fixedLinearDegreeFiveBlock e ⊔ fixedCubicDegreeFiveBlock g := by
  let I := fixedLinearDegreeFiveBlock e ⊔ fixedCubicDegreeFiveBlock g
  have hle : I ≤ LinearMap.ker (flatHomogeneousEvaluation hflat 5) := by
    apply sup_le
    · rintro _ ⟨F, rfl⟩
      rw [LinearMap.mem_ker]
      change flatHomogeneousEvaluation hflat (1 + 4)
          (formMul e F) = 0
      rw [flatHomogeneousEvaluation_formMul]
      have heZero : flatHomogeneousEvaluation hflat 1 e = 0 := by
        rw [flatHomogeneousEvaluation_one]
        have he1 : e ∈ LinearMap.ker (flatRhoOne hflat) := by
          rw [hK1]
          exact Submodule.mem_span_singleton_self e
        exact LinearMap.mem_ker.mp he1
      rw [heZero]
      exact zero_mul _
    · rintro _ ⟨Q, rfl⟩
      rw [LinearMap.mem_ker]
      change flatHomogeneousEvaluation hflat (3 + 2)
          (formMul g Q) = 0
      rw [flatHomogeneousEvaluation_formMul,
        flatHomogeneousEvaluation_three]
      have hgKer : g ∈ LinearMap.ker (flatRhoThree hflat) := by
        rw [hK]
        unfold binaryFlat33CompleteIntersectionCubicSpace
        exact Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self g)
      rw [LinearMap.mem_ker.mp hgKer]
      exact zero_mul _
  have hkerDim : Module.finrank ℝ
      (LinearMap.ker (flatHomogeneousEvaluation hflat 5)) = 18 := by
    have hrange : LinearMap.range (flatHomogeneousEvaluation hflat 5) = ⊤ :=
      LinearMap.range_eq_top.mpr
        (flatHomogeneousEvaluation_five_surjective hflat)
    have hranknull :=
      (flatHomogeneousEvaluation hflat 5).finrank_range_add_finrank_ker
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (flatHomogeneousEvaluation hflat 5)) = 3 := by
      rw [hrange, finrank_top, finrank_flatOperatorAlgebra hflat, h2]
    have heq : 3 + Module.finrank ℝ
        (LinearMap.ker (flatHomogeneousEvaluation hflat 5)) = 21 := by
      calc
        _ = Module.finrank ℝ
              (LinearMap.range (flatHomogeneousEvaluation hflat 5)) +
            Module.finrank ℝ
              (LinearMap.ker (flatHomogeneousEvaluation hflat 5)) := by
          rw [hrangeDim]
        _ = Module.finrank ℝ (Form 5) := hranknull
        _ = 21 := finrank_form_five
    omega
  have hIDim : Module.finrank ℝ I = 18 := by
    exact finrank_canonicalCI_degreeFive_blocks hflat h2 e g he hg hK
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hIDim, hkerDim])).symm

end TernarySextic
