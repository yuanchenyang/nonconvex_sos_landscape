import TernarySextic.TernarySexticProof.ApolarSymmetry
import TernarySextic.TernarySexticProof.LinearPairProducts
import TernarySextic.TernarySexticProof.LinearMatrixRankOne
import TernarySextic.TernarySexticProof.HilbertBurchSyzygyDescent
import TernarySextic.TernarySexticProof.ProductSpaces
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

theorem finrank_leftApolarKernel_two_of_hilbert_eq_five
    {lambda : ApolarFunctional}
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    Module.finrank ℝ (leftApolarKernel lambda 2 4) = 1 := by
  have hrank := (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
  rw [finrank_form_two] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 2 4)) = 5 at h2
  rw [h2] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 2 4)) = 1
  omega

theorem finrank_leftApolarKernel_three_of_hilbert_eq_five
    {lambda : ApolarFunctional}
    (h3 : apolarHilbertValue lambda 3 3 = 5) :
    Module.finrank ℝ (leftApolarKernel lambda 3 3) = 5 := by
  have hrank := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  rw [finrank_form_three] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 3 3)) = 5 at h3
  rw [h3] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 3 3)) = 5
  omega

theorem finrank_leftApolarKernel_four_of_hilbert_eq_five
    {lambda : ApolarFunctional}
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    Module.finrank ℝ (leftApolarKernel lambda 4 2) = 10 := by
  have h4 : apolarHilbertValue lambda 4 2 = 5 := by
    rw [apolarHilbertValue_comm]
    exact h2
  have hrank := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
  rw [form_finrank_four] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 4 2)) = 5 at h4
  rw [h4] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 4 2)) = 10
  omega

theorem exists_nonzero_degreeTwoApolarQuadric55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    ∃ q : Form 2, q ∈ leftApolarKernel lambda 2 4 ∧ q ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  have hdim := finrank_leftApolarKernel_two_of_hilbert_eq_five h2
  rw [hbot] at hdim
  simp at hdim

noncomputable def degreeTwoApolarQuadric55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) : Form 2 :=
  Classical.choose (exists_nonzero_degreeTwoApolarQuadric55 lambda h2)

theorem degreeTwoApolarQuadric55_mem
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    degreeTwoApolarQuadric55 lambda h2 ∈
      leftApolarKernel lambda 2 4 :=
  (Classical.choose_spec
    (exists_nonzero_degreeTwoApolarQuadric55 lambda h2)).1

theorem degreeTwoApolarQuadric55_ne_zero
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    degreeTwoApolarQuadric55 lambda h2 ≠ 0 := by
  exact (Classical.choose_spec
    (exists_nonzero_degreeTwoApolarQuadric55 lambda h2)).2

def quadricLinearMultiplesToKernel55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    Form 1 →ₗ[ℝ] leftApolarKernel lambda 3 3 where
  toFun ell := ⟨formMul (degreeTwoApolarQuadric55 lambda h2) ell,
    formMul_mem_leftApolarKernel _ _
      (degreeTwoApolarQuadric55_mem lambda h2)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact formMul_add_right _ _ _
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact formMul_smul_right _ r _

theorem quadricLinearMultiplesToKernel55_injective
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) :
    Function.Injective (quadricLinearMultiplesToKernel55 lambda h2) := by
  intro a b hab
  apply Subtype.ext
  have hval := congrArg (fun x : leftApolarKernel lambda 3 3 ↦ x.1.1) hab
  change (degreeTwoApolarQuadric55 lambda h2).1 * a.1 =
    (degreeTwoApolarQuadric55 lambda h2).1 * b.1 at hval
  exact mul_left_cancel₀
    (by
      intro hz
      apply degreeTwoApolarQuadric55_ne_zero lambda h2
      apply Subtype.ext
      exact hz)
    hval

structure Flat55GeneratorData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5) where
  cubic : Fin 2 → Form 3
  cubic_mem : ∀ i : Fin 2, cubic i ∈ leftApolarKernel lambda 3 3
  generatorMap : (Form 1 × (Fin 2 → ℝ)) →ₗ[ℝ]
    leftApolarKernel lambda 3 3
  generatorMap_apply : ∀ x : Form 1 × (Fin 2 → ℝ),
    (generatorMap x).1 =
      formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
        ∑ i : Fin 2, x.2 i • cubic i
  generatorMap_bijective : Function.Bijective generatorMap

theorem exists_flat55GeneratorData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (h3 : apolarHilbertValue lambda 3 3 = 5) :
    Nonempty (Flat55GeneratorData lambda h2) := by
  let q := degreeTwoApolarQuadric55 lambda h2
  let qMul : Form 1 →ₗ[ℝ] Form 3 := formMulLeft q
  let Q : Submodule ℝ (Form 3) := LinearMap.range qMul
  let K := leftApolarKernel lambda 3 3
  have hqMulInj : Function.Injective qMul := by
    intro a b hab
    apply Subtype.ext
    have hval := congrArg Subtype.val hab
    exact mul_left_cancel₀
      (by
        intro hz
        apply degreeTwoApolarQuadric55_ne_zero lambda h2
        apply Subtype.ext
        exact hz)
      hval
  have hQdim : Module.finrank ℝ Q = 3 := by
    rw [show Q = LinearMap.range qMul by rfl]
    rw [LinearMap.finrank_range_of_inj hqMulInj]
    exact finrank_form_one
  have hQleK : Q ≤ K := by
    rintro _ ⟨ell, rfl⟩
    exact formMul_mem_leftApolarKernel q ell
      (degreeTwoApolarQuadric55_mem lambda h2)
  have hQltK : Q < K := by
    refine lt_of_le_of_ne hQleK ?_
    intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 3) ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ Q = Module.finrank ℝ K at hdim
    rw [hQdim,
      finrank_leftApolarKernel_three_of_hilbert_eq_five h3] at hdim
    omega
  obtain ⟨f, hfK, hfQ⟩ := SetLike.exists_of_lt hQltK
  have hfne : f ≠ 0 := by
    intro hfzero
    apply hfQ
    rw [hfzero]
    exact Q.zero_mem
  let Qf : Submodule ℝ (Form 3) := Q ⊔ ℝ ∙ f
  have hQfDim : Module.finrank ℝ Qf = 4 := by
    have hdis : Disjoint Q (ℝ ∙ f) :=
      Submodule.disjoint_span_singleton_of_notMem hfQ
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Q (ℝ ∙ f)
    rw [hdis.eq_bot, finrank_bot,
      finrank_span_singleton hfne, hQdim] at hdim
    simpa [Qf] using hdim
  have hQfLeK : Qf ≤ K := by
    apply sup_le hQleK
    exact (Submodule.span_singleton_le_iff_mem f K).mpr hfK
  have hQfltK : Qf < K := by
    refine lt_of_le_of_ne hQfLeK ?_
    intro heq
    have hdim := congrArg
      (fun S : Submodule ℝ (Form 3) ↦ Module.finrank ℝ S) heq
    change Module.finrank ℝ Qf = Module.finrank ℝ K at hdim
    rw [hQfDim,
      finrank_leftApolarKernel_three_of_hilbert_eq_five h3] at hdim
    omega
  obtain ⟨g, hgK, hgQf⟩ := SetLike.exists_of_lt hQfltK
  let cubic : Fin 2 → Form 3 := ![f, g]
  let W : Submodule ℝ (Form 3) :=
    Submodule.span ℝ (Set.range cubic)
  let P : Submodule ℝ (Form 3) := Q ⊔ W
  have hPleK : P ≤ K := by
    apply sup_le hQleK
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hfK
    · exact hgK
  have hKleP : K ≤ P := by
    have hQfLeP : Qf ≤ P := by
      apply sup_le_sup
      · exact le_rfl
      · exact (Submodule.span_singleton_le_iff_mem f W).mpr
          (Submodule.subset_span ⟨0, rfl⟩)
    have hgP : g ∈ P := by
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact ⟨1, rfl⟩
    have hQfg : Qf ⊔ ℝ ∙ g ≤ P :=
      sup_le hQfLeP ((Submodule.span_singleton_le_iff_mem g P).mpr hgP)
    have hdis : Disjoint Qf (ℝ ∙ g) :=
      Submodule.disjoint_span_singleton_of_notMem hgQf
    have hg_ne : g ≠ 0 := by
      intro hz
      apply hgQf
      rw [hz]
      exact Qf.zero_mem
    have hdim :=
      Submodule.finrank_sup_add_finrank_inf_eq Qf (ℝ ∙ g)
    rw [hdis.eq_bot, finrank_bot,
      finrank_span_singleton hg_ne, hQfDim] at hdim
    let Qfg : Submodule ℝ (Form 3) := Qf ⊔ ℝ ∙ g
    have hsubdim : Module.finrank ℝ Qfg = 5 := by
      dsimp only [Qfg]
      omega
    have hPdim : 5 ≤ Module.finrank ℝ P := by
      calc
        5 = Module.finrank ℝ Qfg := hsubdim.symm
        _ ≤ Module.finrank ℝ P := Submodule.finrank_mono (by
          simpa [Qfg] using hQfg)
    intro x hx
    have hKdim : Module.finrank ℝ K = 5 :=
      finrank_leftApolarKernel_three_of_hilbert_eq_five h3
    have hPdimUpper : Module.finrank ℝ P ≤ 5 :=
      (Submodule.finrank_mono hPleK).trans_eq hKdim
    have hPdimEq : Module.finrank ℝ P = Module.finrank ℝ K := by
      rw [hKdim]
      omega
    have hPeqK : P = K :=
      Submodule.eq_of_le_of_finrank_eq hPleK hPdimEq
    rw [hPeqK]
    exact hx
  have hPeqK : P = K := le_antisymm hPleK hKleP
  let G : (Form 1 × (Fin 2 → ℝ)) →ₗ[ℝ] K := {
    toFun := fun x ↦ ⟨formMul q x.1 + ∑ i : Fin 2, x.2 i • cubic i, by
      rw [← hPeqK]
      apply P.add_mem
      · apply Submodule.mem_sup_left
        exact ⟨x.1, rfl⟩
      · apply Submodule.mem_sup_right
        exact Submodule.sum_mem W fun i _hi ↦
          W.smul_mem (x.2 i)
            (Submodule.subset_span ⟨i, rfl⟩)⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      simp [formMul, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul]
      ring
    map_smul' := by
      intro r x
      apply Subtype.ext
      apply Subtype.ext
      simp [formMul, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul]
      ring }
  have hGsurj : Function.Surjective G := by
    intro z
    have hzP : z.1 ∈ P := by rw [hPeqK]; exact z.2
    change z.1 ∈ Q ⊔ W at hzP
    rw [Submodule.mem_sup] at hzP
    obtain ⟨y, hyQ, w, hwW, hyw⟩ := hzP
    obtain ⟨ell, hell⟩ := hyQ
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwW
    refine ⟨(ell, c), ?_⟩
    apply Subtype.ext
    change formMul q ell + ∑ i : Fin 2, c i • cubic i = z.1
    change formMul q ell = y at hell
    rw [hell, hc]
    exact hyw
  have hGinj : Function.Injective G := by
    have hdomain : Module.finrank ℝ
        (Form 1 × (Fin 2 → ℝ)) = 5 := by
      norm_num [Module.finrank_prod, Module.finrank_fin_fun,
        finrank_form_one]
    have hcodomain : Module.finrank ℝ K = 5 :=
      finrank_leftApolarKernel_three_of_hilbert_eq_five h3
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdomain.trans hcodomain.symm)).mpr
    exact hGsurj
  refine ⟨{
    cubic := cubic
    cubic_mem := fun i ↦ by
      fin_cases i
      · exact hfK
      · exact hgK
    generatorMap := G
    generatorMap_apply := fun _ ↦ rfl
    generatorMap_bijective := ⟨hGinj, hGsurj⟩ }⟩

def mixedGeneratorRelationMap55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    (Form 2 × (Fin 2 → Form 1)) →ₗ[ℝ] Form 4 where
  toFun x :=
    formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
      ∑ i : Fin 2, formMul (D.cubic i) (x.2 i)
  map_add' := by
    intro x y
    apply Subtype.ext
    simp [formMul, Fin.sum_univ_two]
    ring
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp [formMul, Fin.sum_univ_two]

@[simp] theorem mixedGeneratorRelationMap55_apply
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2)
    (x : Form 2 × (Fin 2 → Form 1)) :
    mixedGeneratorRelationMap55 lambda h2 D x =
      formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
        ∑ i : Fin 2, formMul (D.cubic i) (x.2 i) := rfl

theorem mixedGeneratorRelationMap55_range_le_apolarKernel
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    LinearMap.range (mixedGeneratorRelationMap55 lambda h2 D) ≤
      leftApolarKernel lambda 4 2 := by
  rintro _ ⟨x, rfl⟩
  apply (leftApolarKernel lambda 4 2).add_mem
  · exact formMul_mem_leftApolarKernel
      (degreeTwoApolarQuadric55 lambda h2) x.1
      (degreeTwoApolarQuadric55_mem lambda h2)
  · exact Submodule.sum_mem _ fun i _hi ↦
      formMul_mem_leftApolarKernel (D.cubic i) (x.2 i)
        (D.cubic_mem i)

theorem finrank_ker_mixedGeneratorRelationMap55_ge_two
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    2 ≤ Module.finrank ℝ
      (LinearMap.ker (mixedGeneratorRelationMap55 lambda h2 D)) := by
  let T := mixedGeneratorRelationMap55 lambda h2 D
  change 2 ≤ Module.finrank ℝ (LinearMap.ker T)
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 10 := by
    exact (Submodule.finrank_mono
      (mixedGeneratorRelationMap55_range_le_apolarKernel lambda h2 D)).trans_eq
        (finrank_leftApolarKernel_four_of_hilbert_eq_five h2)
  have hranknull := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ
      (Form 2 × (Fin 2 → Form 1)) = 12 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      finrank_form_two, finrank_form_one]
    norm_num
  rw [hdomain] at hranknull
  omega

def mixedRelationLinearRowProjection55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    LinearMap.ker (mixedGeneratorRelationMap55 lambda h2 D) →ₗ[ℝ]
      (Fin 2 → Form 1) where
  toFun x := x.1.2
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

theorem mixedRelationLinearRowProjection55_injective
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    Function.Injective (mixedRelationLinearRowProjection55 lambda h2 D) := by
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · have hx := x.2
    have hy := y.2
    rw [LinearMap.mem_ker] at hx hy
    change x.1.2 = y.1.2 at hxy
    have hprod : formMul (degreeTwoApolarQuadric55 lambda h2) x.1.1 =
        formMul (degreeTwoApolarQuadric55 lambda h2) y.1.1 := by
      rw [mixedGeneratorRelationMap55_apply] at hx hy
      calc
        formMul (degreeTwoApolarQuadric55 lambda h2) x.1.1 =
            -(∑ i : Fin 2, formMul (D.cubic i) (x.1.2 i)) :=
          eq_neg_of_add_eq_zero_left hx
        _ = -(∑ i : Fin 2, formMul (D.cubic i) (y.1.2 i)) := by
          rw [hxy]
        _ = formMul (degreeTwoApolarQuadric55 lambda h2) y.1.1 :=
          (eq_neg_of_add_eq_zero_left hy).symm
    apply Subtype.ext
    exact mul_left_cancel₀
      (by
        intro hz
        apply degreeTwoApolarQuadric55_ne_zero lambda h2
        apply Subtype.ext
        exact hz)
      (congrArg Subtype.val hprod)
  · exact hxy

structure Flat55RelationData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) where
  quadraticRow : Fin 2 → Form 2
  linearRows : Fin 2 → Fin 2 → Form 1
  relation : ∀ j : Fin 2,
    mixedGeneratorRelationMap55 lambda h2 D
      (quadraticRow j, linearRows j) = 0
  linearRows_linearIndependent : LinearIndependent ℝ linearRows

theorem exists_flat55RelationData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2) :
    Nonempty (Flat55RelationData lambda h2 D) := by
  let T := mixedGeneratorRelationMap55 lambda h2 D
  obtain ⟨sK, hsK⟩ := exists_linearIndependent_of_le_finrank
    (finrank_ker_mixedGeneratorRelationMap55_ge_two lambda h2 D)
  have hrows : LinearIndependent ℝ
      (fun j ↦ (sK j).1.2 : Fin 2 → Fin 2 → Form 1) := by
    have hmapped := hsK.map'
      (mixedRelationLinearRowProjection55 lambda h2 D)
      (LinearMap.ker_eq_bot.mpr
        (mixedRelationLinearRowProjection55_injective lambda h2 D))
    exact hmapped
  refine ⟨{
    quadraticRow := fun j ↦ (sK j).1.1
    linearRows := fun j ↦ (sK j).1.2
    relation := fun j ↦ ?_
    linearRows_linearIndependent := hrows }⟩
  exact (sK j).2

theorem linearRowsDeterminant_ne_zero_of_flat55Relations
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (D : Flat55GeneratorData lambda h2)
    (R : Flat55RelationData lambda h2 D) :
    linearRowsDeterminant R.linearRows ≠ 0 := by
  intro hdet
  obtain ⟨v, d, hv, hdLI, hshape⟩ :=
    exists_rankOne_factorization_of_linearRowsDeterminant_eq_zero
      R.linearRows_linearIndependent hdet
  let H : Form 3 := v 0 • D.cubic 0 + v 1 • D.cubic 1
  have hrel : ∀ j : Fin 2,
      formMul (degreeTwoApolarQuadric55 lambda h2) (R.quadraticRow j) +
        formMul H (d j) = 0 := by
    intro j
    have hj := R.relation j
    rw [mixedGeneratorRelationMap55_apply] at hj
    rw [Fin.sum_univ_two] at hj
    change formMul (degreeTwoApolarQuadric55 lambda h2)
        (R.quadraticRow j) +
      (formMul (D.cubic 0) (R.linearRows j 0) +
        formMul (D.cubic 1) (R.linearRows j 1)) = 0 at hj
    rw [hshape j 0, hshape j 1,
      formMul_smul_right, formMul_smul_right] at hj
    apply Subtype.ext
    have hjval := congrArg Subtype.val hj
    simp only [H, formMul, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_zero, MvPolynomial.smul_eq_C_mul] at hjval ⊢
    rw [add_mul, mul_assoc, mul_assoc]
    exact hjval
  have hcross : formMul (R.quadraticRow 0) (d 1) =
      formMul (R.quadraticRow 1) (d 0) := by
    have h0 := congrArg Subtype.val (hrel 0)
    have h1 := congrArg Subtype.val (hrel 1)
    have hqne : (degreeTwoApolarQuadric55 lambda h2).1 ≠ 0 := by
      intro hz
      apply degreeTwoApolarQuadric55_ne_zero lambda h2
      apply Subtype.ext
      exact hz
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hqne
    change (degreeTwoApolarQuadric55 lambda h2).1 *
      ((R.quadraticRow 0).1 * (d 1).1 -
        (R.quadraticRow 1).1 * (d 0).1) = 0
    change (degreeTwoApolarQuadric55 lambda h2).1 *
        (R.quadraticRow 0).1 + H.1 * (d 0).1 = 0 at h0
    change (degreeTwoApolarQuadric55 lambda h2).1 *
        (R.quadraticRow 1).1 + H.1 * (d 1).1 = 0 at h1
    linear_combination (d 1).1 * h0 - (d 0).1 * h1
  obtain ⟨ell, hA0, _hA1⟩ :=
    exists_common_linear_cofactor_of_independent_linear_cross hdLI hcross
  have hlow : formMul (degreeTwoApolarQuadric55 lambda h2) ell + H = 0 := by
    have h0 := congrArg Subtype.val (hrel 0)
    have hA0val := congrArg Subtype.val hA0
    have hd0ne : (d 0).1 ≠ 0 := by
      intro hz
      exact LinearIndependent.ne_zero (0 : Fin 2) hdLI
        (by apply Subtype.ext; exact hz)
    apply Subtype.ext
    apply (mul_eq_zero.mp ?_).resolve_left hd0ne
    change (d 0).1 *
      ((degreeTwoApolarQuadric55 lambda h2).1 * ell.1 + H.1) = 0
    change (degreeTwoApolarQuadric55 lambda h2).1 *
        (R.quadraticRow 0).1 + H.1 * (d 0).1 = 0 at h0
    change (R.quadraticRow 0).1 = (d 0).1 * ell.1 at hA0val
    rw [hA0val] at h0
    linear_combination h0
  have hmap : D.generatorMap (ell, v) = 0 := by
    apply Subtype.ext
    rw [D.generatorMap_apply]
    rw [Fin.sum_univ_two]
    exact hlow
  have hxzero : (ell, v) = 0 := by
    apply D.generatorMap_bijective.1
    simpa using hmap
  apply hv
  exact congrArg Prod.snd hxzero

end TernarySextic
