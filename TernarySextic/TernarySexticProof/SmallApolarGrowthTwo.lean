import TernarySextic.TernarySexticProof.SmallApolarGrowthOne
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The codimension-two Macaulay step.  The key point is that a linear
family of rank-one maps to a two-dimensional quotient has a common kernel.
Associativity of multiplication rules out that rank-one alternative, so
some multiplication by a linear form is onto. -/

private theorem range_eq_span_of_finrank_le_one_of_apply_ne_zero
    {U Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ Q]
    (f : U →ₗ[ℝ] Q) (hrank : Module.finrank ℝ (LinearMap.range f) ≤ 1)
    {u : U} (hu : f u ≠ 0) :
    LinearMap.range f = ℝ ∙ f u := by
  have hspanLe : ℝ ∙ f u ≤ LinearMap.range f :=
    (Submodule.span_singleton_le_iff_mem (f u) (LinearMap.range f)).mpr
      ⟨u, rfl⟩
  have hspanRank : Module.finrank ℝ (ℝ ∙ f u) = 1 :=
    finrank_span_singleton hu
  have hrangeLower : 1 ≤ Module.finrank ℝ (LinearMap.range f) := by
    rw [← hspanRank]
    exact Submodule.finrank_mono hspanLe
  exact (Submodule.eq_of_le_of_finrank_eq hspanLe (by omega)).symm

private theorem linearIndependent_pair_of_disjoint_ranges
    {U Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q]
    (f g : U →ₗ[ℝ] Q)
    (hdisj : Disjoint (LinearMap.range f) (LinearMap.range g))
    {u v : U} (hgu : g u ≠ 0) (hfv : f v ≠ 0) :
    LinearIndependent ℝ ![g u, f v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have haInG : a • g u ∈ LinearMap.range g :=
    (LinearMap.range g).smul_mem a ⟨u, rfl⟩
  have haEq : a • g u = -(b • f v) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hab
  have haInF : a • g u ∈ LinearMap.range f := by
    rw [haEq]
    exact (LinearMap.range f).neg_mem
      ((LinearMap.range f).smul_mem b ⟨v, rfl⟩)
  have haZero : a • g u = 0 :=
    Submodule.disjoint_def.mp hdisj (a • g u) haInF haInG
  have ha : a = 0 := by
    simpa [hgu] using haZero
  have hbZero : b • f v = 0 := by
    simpa [ha] using hab
  have hb : b = 0 := by
    simpa [hfv] using hbZero
  exact ⟨ha, hb⟩

private theorem ker_le_of_disjoint_rank_one_sum
    {U Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ Q]
    (f g : U →ₗ[ℝ] Q) (hf : f ≠ 0)
    (hg : Module.finrank ℝ (LinearMap.range g) ≤ 1)
    (hdisj : Disjoint (LinearMap.range f) (LinearMap.range g))
    (hadd : Module.finrank ℝ (LinearMap.range (f + g)) ≤ 1) :
    LinearMap.ker f ≤ LinearMap.ker g := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  by_contra hgu
  have hex : ∃ v : U, f v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    ext v
    exact hall v
  obtain ⟨v, hfv⟩ := hex
  have hgrange :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero g hg hgu
  have hgv : g v ∈ ℝ ∙ g u := by
    rw [← hgrange]
    exact ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgv
  have hguRange : g u ∈ LinearMap.range (f + g) := by
    refine ⟨u, ?_⟩
    simp [hu]
  have hfvRange : f v ∈ LinearMap.range (f + g) := by
    refine ⟨v - c • u, ?_⟩
    simp only [LinearMap.add_apply, map_sub, map_smul, hu]
    rw [← hc]
    module
  have hLI : LinearIndependent ℝ ![g u, f v] :=
    linearIndependent_pair_of_disjoint_ranges f g hdisj hgu hfv
  have hspanLe : Submodule.span ℝ (Set.range ![g u, f v]) ≤
      LinearMap.range (f + g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hguRange
    · exact hfvRange
  have htwo : 2 ≤ Module.finrank ℝ (LinearMap.range (f + g)) := by
    calc
      2 = Module.finrank ℝ
          (Submodule.span ℝ (Set.range ![g u, f v])) := by
        rw [finrank_span_eq_card hLI]
        simp
      _ ≤ Module.finrank ℝ (LinearMap.range (f + g)) :=
        Submodule.finrank_mono hspanLe
  omega

private theorem common_kernel_of_rank_one_linear_family
    {U V Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Q]
    (M : V →ₗ[ℝ] (U →ₗ[ℝ] Q))
    (hrank : ∀ z, Module.finrank ℝ (LinearMap.range (M z)) ≤ 1)
    {x y : V} {px py : U}
    (hxy : LinearIndependent ℝ ![M x px, M y py]) :
    ∀ z, LinearMap.ker (M x) ≤ LinearMap.ker (M z) := by
  have hx : M x px ≠ 0 := LinearIndependent.ne_zero 0 hxy
  have hy : M y py ≠ 0 := LinearIndependent.ne_zero 1 hxy
  have hMx : M x ≠ 0 := by
    intro hzero
    exact hx (by rw [hzero]; rfl)
  have hMy : M y ≠ 0 := by
    intro hzero
    exact hy (by rw [hzero]; rfl)
  have hRangeX :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero (M x) (hrank x) hx
  have hRangeY :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero (M y) (hrank y) hy
  have hyNot : M y py ∉ ℝ ∙ M x px := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ((LinearIndependent.pair_iff' hx).mp hxy c) hc
  have hdisjXY : Disjoint (LinearMap.range (M x))
      (LinearMap.range (M y)) := by
    rw [hRangeX, hRangeY]
    exact Submodule.disjoint_span_singleton_of_notMem hyNot
  have haddXY : Module.finrank ℝ
      (LinearMap.range (M x + M y)) ≤ 1 := by
    have h := hrank (x + y)
    rw [M.map_add] at h
    exact h
  have hkerXY : LinearMap.ker (M x) ≤ LinearMap.ker (M y) :=
    ker_le_of_disjoint_rank_one_sum (M x) (M y) hMx (hrank y)
      hdisjXY haddXY
  intro z
  by_cases hz : M z = 0
  · rw [hz]
    simp
  have hexz : ∃ pz : U, M z pz ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    ext pz
    exact hall pz
  obtain ⟨pz, hpz⟩ := hexz
  have hRangeZ :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero (M z) (hrank z) hpz
  by_cases hpzX : M z pz ∈ LinearMap.range (M x)
  · have hZleX : LinearMap.range (M z) ≤ LinearMap.range (M x) := by
      rw [hRangeZ]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr hpzX
    have hdisjYZ : Disjoint (LinearMap.range (M y))
        (LinearMap.range (M z)) :=
      hdisjXY.symm.mono le_rfl hZleX
    have haddYZ : Module.finrank ℝ
        (LinearMap.range (M y + M z)) ≤ 1 := by
      have h := hrank (y + z)
      rw [M.map_add] at h
      exact h
    exact hkerXY.trans
      (ker_le_of_disjoint_rank_one_sum (M y) (M z) hMy (hrank z)
        hdisjYZ haddYZ)
  · have hdisjXZ : Disjoint (LinearMap.range (M x))
        (LinearMap.range (M z)) := by
      rw [hRangeZ]
      exact Submodule.disjoint_span_singleton_of_notMem hpzX
    have haddXZ : Module.finrank ℝ
        (LinearMap.range (M x + M z)) ≤ 1 := by
      have h := hrank (x + z)
      rw [M.map_add] at h
      exact h
    exact ker_le_of_disjoint_rank_one_sum (M x) (M z) hMx (hrank z)
      hdisjXZ haddXZ

private theorem rank_one_linear_family_factorization
    {U V Q : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Q]
    (M : V →ₗ[ℝ] (U →ₗ[ℝ] Q))
    (hrank : ∀ z, Module.finrank ℝ (LinearMap.range (M z)) ≤ 1)
    {x y : V} {px py : U}
    (hxy : LinearIndependent ℝ ![M x px, M y py]) :
    ∃ (p₀ : U) (alpha : U →ₗ[ℝ] ℝ),
      alpha p₀ = 1 ∧
      LinearIndependent ℝ ![M x p₀, M y p₀] ∧
      ∀ z p, M z p = alpha p • M z p₀ := by
  have hx : M x px ≠ 0 := LinearIndependent.ne_zero 0 hxy
  have hy : M y py ≠ 0 := LinearIndependent.ne_zero 1 hxy
  have hMy : M y ≠ 0 := by
    intro hzero
    exact hy (by rw [hzero]; rfl)
  have hRangeX :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero (M x) (hrank x) hx
  have hRangeY :=
    range_eq_span_of_finrank_le_one_of_apply_ne_zero (M y) (hrank y) hy
  have hyNot : M y py ∉ ℝ ∙ M x px := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ((LinearIndependent.pair_iff' hx).mp hxy c) hc
  have hdisjXY : Disjoint (LinearMap.range (M x))
      (LinearMap.range (M y)) := by
    rw [hRangeX, hRangeY]
    exact Submodule.disjoint_span_singleton_of_notMem hyNot
  have hkerYX : LinearMap.ker (M y) ≤ LinearMap.ker (M x) :=
    ker_le_of_disjoint_rank_one_sum (M y) (M x) hMy (hrank x)
      hdisjXY.symm (by
        have h := hrank (y + x)
        rw [M.map_add] at h
        exact h)
  have hcommon := common_kernel_of_rank_one_linear_family M hrank hxy
  have hMypx : M y px ≠ 0 := by
    intro hzero
    have hmem : px ∈ LinearMap.ker (M y) := by
      rw [LinearMap.mem_ker]
      exact hzero
    have : px ∈ LinearMap.ker (M x) := hkerYX hmem
    exact hx (by simpa [LinearMap.mem_ker] using this)
  have hpLI : LinearIndependent ℝ ![M x px, M y px] :=
    linearIndependent_pair_of_disjoint_ranges (M y) (M x)
      hdisjXY.symm hx hMypx
  obtain ⟨phi, hphi⟩ := Module.Projective.exists_dual_eq_one ℝ hx
  let alpha : U →ₗ[ℝ] ℝ := phi.comp (M x)
  have halpha : alpha px = 1 := by
    exact hphi
  refine ⟨px, alpha, halpha, hpLI, ?_⟩
  intro z p
  have hpRange : M x p ∈ ℝ ∙ M x px := by
    rw [← hRangeX]
    exact ⟨p, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hpRange
  have hcAlpha : c = alpha p := by
    change c = phi (M x p)
    rw [← hc]
    simp [hphi]
  have hdiff : p - alpha p • px ∈ LinearMap.ker (M x) := by
    rw [LinearMap.mem_ker]
    rw [map_sub, map_smul, ← hcAlpha, hc]
    simp
  have hzdiff : p - alpha p • px ∈ LinearMap.ker (M z) :=
    hcommon z hdiff
  rw [LinearMap.mem_ker] at hzdiff
  rw [map_sub, map_smul] at hzdiff
  exact sub_eq_zero.mp hzdiff

private def quarticQuotientProductFamily (H : Submodule ℝ (Form 4)) :
    Form 1 →ₗ[ℝ] (Form 3 →ₗ[ℝ] (Form 4 ⧸ H)) where
  toFun ell := H.mkQ.comp (formMulRight ell)
  map_add' := by
    intro x y
    ext p
    change H.mkQ (formMul p (x + y)) =
      H.mkQ (formMul p x) + H.mkQ (formMul p y)
    rw [formMul_add_right, map_add]
  map_smul' := by
    intro c x
    ext p
    change H.mkQ (formMul p (c • x)) = c • H.mkQ (formMul p x)
    rw [formMul_smul_right, map_smul]

@[simp] private theorem quarticQuotientProductFamily_apply
    (H : Submodule ℝ (Form 4)) (ell : Form 1) (p : Form 3) :
    quarticQuotientProductFamily H ell p =
      H.mkQ (formMul p ell) := rfl

private theorem span_quarticQuotient_products_eq_top
    (H : Submodule ℝ (Form 4)) :
    Submodule.span ℝ
        (Set.range fun x : Form 3 × Form 1 ↦
          quarticQuotientProductFamily H x.2 x.1) = ⊤ := by
  apply top_unique
  intro q _hq
  refine Submodule.Quotient.induction_on H q ?_
  intro f
  have hf : f ∈ submoduleProduct
      (⊤ : Submodule ℝ (Form 3)) (⊤ : Submodule ℝ (Form 1)) := by
    rw [submoduleProduct_top_eq_top]
    trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      exact Submodule.subset_span ⟨
        ((x.1 : Form 3), (x.2 : Form 1)), rfl⟩
  | zero => exact Submodule.zero_mem _
  | add f g _hf _hg hfmem hgmem =>
      simpa using (Submodule.add_mem _ hfmem hgmem)
  | smul c f _hf hfmem =>
      simpa using (Submodule.smul_mem _ c hfmem)

private theorem exists_linearIndependent_pair_of_span_range_eq_top
    {I Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ Q]
    (s : I → Q) (hQ : Module.finrank ℝ Q = 2)
    (hspan : Submodule.span ℝ (Set.range s) = ⊤) :
    ∃ i j, LinearIndependent ℝ ![s i, s j] := by
  have hex : ∃ i, s i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Submodule.span ℝ (Set.range s) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact hall i
    have := congrArg
      (fun S : Submodule ℝ Q ↦ Module.finrank ℝ S)
      (hspan.symm.trans hbot)
    simp [hQ] at this
  obtain ⟨i, hi⟩ := hex
  have hexj : ∃ j, s j ∉ ℝ ∙ s i := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℝ (Set.range s) ≤ ℝ ∙ s i := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact hall j
    have htopLe : (⊤ : Submodule ℝ Q) ≤ ℝ ∙ s i := by
      rw [← hspan]
      exact hle
    have hdim := Submodule.finrank_mono htopLe
    rw [finrank_top, hQ, finrank_span_singleton hi] at hdim
    omega
  obtain ⟨j, hj⟩ := hexj
  refine ⟨i, j, (LinearIndependent.pair_iff' hi).mpr ?_⟩
  intro c hc
  exact hj (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)

private theorem exists_surjective_quarticQuotientProductFamily_of_finrank_eq_two
    (H : Submodule ℝ (Form 4))
    (hH : Module.finrank ℝ (Form 4 ⧸ H) = 2) :
    ∃ ell : Form 1,
      Function.Surjective (quarticQuotientProductFamily H ell) := by
  let M := quarticQuotientProductFamily H
  let s : Form 3 × Form 1 → (Form 4 ⧸ H) :=
    fun z ↦ M z.2 z.1
  have hspan : Submodule.span ℝ (Set.range s) = ⊤ := by
    simpa [M, s] using span_quarticQuotient_products_eq_top H
  obtain ⟨ix, iy, hxy⟩ :=
    exists_linearIndependent_pair_of_span_range_eq_top s hH hspan
  let px : Form 3 := ix.1
  let py : Form 3 := iy.1
  let x : Form 1 := ix.2
  let y : Form 1 := iy.2
  have hxy' : LinearIndependent ℝ ![M x px, M y py] := by
    simpa [s, px, py, x, y] using hxy
  by_contra hnone
  push Not at hnone
  have hrank (z : Form 1) :
      Module.finrank ℝ (LinearMap.range (M z)) ≤ 1 := by
    have hnotTop : LinearMap.range (M z) ≠ ⊤ := by
      intro htop
      exact hnone z (LinearMap.range_eq_top.mp htop)
    have hlt : LinearMap.range (M z) < ⊤ :=
      (lt_top_iff_ne_top).mpr hnotTop
    have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top, hH] at hdimlt
    omega
  obtain ⟨p₀, alpha, halpha, hpLI, hfactor⟩ :=
    rank_one_linear_family_factorization M hrank hxy'
  have hassoc (r : Form 2) (a b : Form 1) :
      M b (formMul r a) = M a (formMul r b) := by
    have hforms : formMul (formMul r a) b =
        formMul (formMul r b) a := by
      apply Subtype.ext
      simp [formMul]
      ring
    simpa [M] using congrArg H.mkQ hforms
  have halphaX (r : Form 2) : alpha (formMul r x) = 0 := by
    have hrel : alpha (formMul r x) • M y p₀ =
        alpha (formMul r y) • M x p₀ := by
      calc
        alpha (formMul r x) • M y p₀ =
            M y (formMul r x) := (hfactor y (formMul r x)).symm
        _ = M x (formMul r y) := hassoc r x y
        _ = alpha (formMul r y) • M x p₀ :=
          hfactor x (formMul r y)
    have hcoeff := LinearIndependent.pair_iff.mp hpLI
      (-alpha (formMul r y)) (alpha (formMul r x)) (by
        calc
          (-alpha (formMul r y)) • M x p₀ +
                alpha (formMul r x) • M y p₀ =
              alpha (formMul r x) • M y p₀ -
                alpha (formMul r y) • M x p₀ := by
            simp [sub_eq_add_neg, add_comm]
          _ = 0 := sub_eq_zero.mpr hrel)
    exact hcoeff.2
  have hproductZero (r : Form 2) (z : Form 1) :
      alpha (formMul r z) = 0 := by
    have hrel : alpha (formMul r x) • M z p₀ =
        alpha (formMul r z) • M x p₀ := by
      calc
        alpha (formMul r x) • M z p₀ =
            M z (formMul r x) := (hfactor z (formMul r x)).symm
        _ = M x (formMul r z) := hassoc r x z
        _ = alpha (formMul r z) • M x p₀ :=
          hfactor x (formMul r z)
    have hsmul : alpha (formMul r z) • M x p₀ = 0 := by
      rw [← hrel, halphaX r, zero_smul]
    exact (smul_eq_zero.mp hsmul).resolve_right
      (LinearIndependent.ne_zero 0 hpLI)
  have halphaZero : alpha = 0 := by
    ext f
    have hf : f ∈ submoduleProduct
        (⊤ : Submodule ℝ (Form 2)) (⊤ : Submodule ℝ (Form 1)) := by
      rw [submoduleProduct_top_eq_top]
      trivial
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨z, rfl⟩ := hf
        exact hproductZero (z.1 : Form 2) (z.2 : Form 1)
    | zero => exact map_zero alpha
    | add f g _hf _hg hfzero hgzero =>
        simpa using congrArg₂ (fun a b : ℝ ↦ a + b) hfzero hgzero
    | smul c f _hf hfzero =>
        simpa using congrArg (fun a : ℝ ↦ c • a) hfzero
  have hone : (1 : ℝ) = 0 := by
    rw [← halpha]
    simp [halphaZero]
  exact one_ne_zero hone

/-- A codimension-two subspace of ternary quartics generates a subspace
of codimension at most two after multiplication by all linear forms. -/
theorem finrank_quotient_submoduleProduct_quartic_codimTwo_linears_le_two
    (H : Submodule ℝ (Form 4))
    (hH : Module.finrank ℝ (Form 4 ⧸ H) = 2) :
    Module.finrank ℝ
        (Form 5 ⧸ submoduleProduct H (⊤ : Submodule ℝ (Form 1))) ≤ 2 := by
  obtain ⟨ell, hell⟩ :=
    exists_surjective_quarticQuotientProductFamily_of_finrank_eq_two H hH
  let P : Submodule ℝ (Form 5) :=
    submoduleProduct H (⊤ : Submodule ℝ (Form 1))
  let raw : Form 4 →ₗ[ℝ] (Form 5 ⧸ P) :=
    P.mkQ.comp (formMulRight ell)
  have hHker : H ≤ LinearMap.ker raw := by
    intro f hf
    rw [LinearMap.mem_ker]
    change P.mkQ (formMul f ell) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact formMul_mem_submoduleProduct hf (by simp)
  let L : (Form 4 ⧸ H) →ₗ[ℝ] (Form 5 ⧸ P) :=
    H.liftQ raw hHker
  have hLsurj : Function.Surjective L := by
    intro q
    refine Submodule.Quotient.induction_on P q ?_
    intro f
    have hf : f ∈ submoduleProduct
        (⊤ : Submodule ℝ (Form 4)) (⊤ : Submodule ℝ (Form 1)) := by
      rw [submoduleProduct_top_eq_top]
      trivial
    have hmem : P.mkQ f ∈ LinearMap.range L := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
          obtain ⟨z, rfl⟩ := hf
          obtain ⟨p, hp⟩ := hell (H.mkQ (z.1 : Form 4))
          have hdiff : formMul p ell - (z.1 : Form 4) ∈ H := by
            apply (Submodule.Quotient.eq H).mp
            simpa using hp
          have htarget :
              formMul (formMul p (z.2 : Form 1)) ell -
                  formMul (z.1 : Form 4) (z.2 : Form 1) ∈ P := by
            have hprod : formMul
                (formMul p ell - (z.1 : Form 4)) (z.2 : Form 1) ∈ P :=
              formMul_mem_submoduleProduct hdiff (by simp)
            have heq :
                formMul (formMul p (z.2 : Form 1)) ell -
                    formMul (z.1 : Form 4) (z.2 : Form 1) =
                  formMul (formMul p ell - (z.1 : Form 4))
                    (z.2 : Form 1) := by
              apply Subtype.ext
              simp [formMul]
              ring
            rw [heq]
            exact hprod
          refine ⟨H.mkQ (formMul p (z.2 : Form 1)), ?_⟩
          change (H.liftQ raw hHker)
              (H.mkQ (formMul p (z.2 : Form 1))) =
            P.mkQ (formMul (z.1 : Form 4) (z.2 : Form 1))
          rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
          exact (Submodule.Quotient.eq P).mpr htarget
      | zero =>
          simp
      | add f g _hf _hg hfmem hgmem =>
          simpa using (LinearMap.range L).add_mem hfmem hgmem
      | smul c f _hf hfmem =>
          simpa using (LinearMap.range L).smul_mem c hfmem
    exact hmem
  have hrange : LinearMap.range L = ⊤ :=
    LinearMap.range_eq_top.mpr hLsurj
  have hdim := LinearMap.finrank_range_le L
  rw [hrange, finrank_top, hH] at hdim
  simpa [P] using hdim

private theorem apolarHilbertValue_eq_finrank_quotient_growthTwo
    (lambda : ApolarFunctional) (a b : ℕ) :
    apolarHilbertValue lambda a b =
      Module.finrank ℝ (Form a ⧸ leftApolarKernel lambda a b) := by
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker
    (apolarPairingAt lambda a b)
  have hquotient :=
    (leftApolarKernel lambda a b).finrank_quotient_add_finrank
  change apolarHilbertValue lambda a b +
      Module.finrank ℝ (leftApolarKernel lambda a b) =
      Module.finrank ℝ (Form a) at hrankNullity
  omega

/-- The codimension-two quartic growth step rules out degree-two apolar
Hilbert value two when the residual sextic has three essential variables. -/
theorem apolarHilbertValue_two_four_ne_two_of_one_five_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    apolarHilbertValue lambda 2 4 ≠ 2 := by
  intro h2
  have h4 : apolarHilbertValue lambda 4 2 = 2 := by
    rw [apolarHilbertValue_comm]
    exact h2
  let K₄ := leftApolarKernel lambda 4 2
  let P := submoduleProduct K₄ (⊤ : Submodule ℝ (Form 1))
  let K₅ := leftApolarKernel lambda 5 1
  have hK₄quot : Module.finrank ℝ (Form 4 ⧸ K₄) = 2 := by
    rw [← apolarHilbertValue_eq_finrank_quotient_growthTwo]
    exact h4
  have hPquot : Module.finrank ℝ (Form 5 ⧸ P) ≤ 2 := by
    simpa [P, K₄] using
      (finrank_quotient_submoduleProduct_quartic_codimTwo_linears_le_two
        K₄ hK₄quot)
  have hPK : P ≤ K₅ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact formMul_mem_leftApolarKernel
      (z.1 : Form 4) (z.2 : Form 1) z.1.2
  let piQ : (Form 5 ⧸ P) →ₗ[ℝ] (Form 5 ⧸ K₅) :=
    P.mapQ K₅ LinearMap.id (by
      intro f hf
      exact hPK hf)
  have hpiQSurj : Function.Surjective piQ := by
    intro qbar
    refine Submodule.Quotient.induction_on K₅ qbar ?_
    intro f
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    simp [piQ, Submodule.mapQ_apply]
  have hK₅quot : Module.finrank ℝ (Form 5 ⧸ K₅) ≤ 2 := by
    have hrange : LinearMap.range piQ = ⊤ :=
      LinearMap.range_eq_top.mpr hpiQSurj
    have hdim := LinearMap.finrank_range_le piQ
    rw [hrange] at hdim
    have hdim' : Module.finrank ℝ (Form 5 ⧸ K₅) ≤
        Module.finrank ℝ (Form 5 ⧸ P) := by
      simpa using hdim
    exact hdim'.trans hPquot
  have h5le : apolarHilbertValue lambda 5 1 ≤ 2 := by
    rw [apolarHilbertValue_eq_finrank_quotient_growthTwo]
    exact hK₅quot
  have h5 : apolarHilbertValue lambda 5 1 = 3 := by
    rw [apolarHilbertValue_comm]
    exact h1
  omega

/-- Three essential variables force at least three independent quadratic
apolar classes. -/
theorem three_le_apolarHilbertValue_two_four_of_one_five_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3) :
    3 ≤ apolarHilbertValue lambda 2 4 := by
  have hne₀ :=
    apolarHilbertValue_two_four_ne_zero_of_one_five_eq_three lambda h1
  have hne₁ :=
    apolarHilbertValue_two_four_ne_one_of_one_five_eq_three lambda h1
  have hne₂ :=
    apolarHilbertValue_two_four_ne_two_of_one_five_eq_three lambda h1
  omega

end TernarySextic
