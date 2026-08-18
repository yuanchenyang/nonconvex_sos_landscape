import TernarySextic.TernarySexticProof.Apolar

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The middle catalecticant of the residual sextic.  This file deliberately
keeps both interfaces used later: a degree-tagged map on `Form 3`, and a
submodule of the ambient polynomial ring. -/

/-- The span of the five cubic factors, without forgetting the affine-chart
polynomial type. -/
def spanU (u : RankFiveVec) : Submodule ℝ Poly :=
  Submodule.span ℝ (Set.range u)

/-- The tagged space of ternary cubics. -/
def cubicSubmodule : Submodule ℝ Poly := formSpace 3

@[simp] theorem mem_cubicSubmodule {q : Poly} :
    q ∈ cubicSubmodule ↔ IsCubic q := Iff.rfl

theorem cubicSubmodule_eq_restrictTotalDegree :
    cubicSubmodule = MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 := by
  exact formSpace_eq_restrictTotalDegree 3

instance cubicSubmodule_moduleFinite : Module.Finite ℝ cubicSubmodule := by
  change Module.Finite ℝ (Form 3)
  infer_instance

theorem finrank_cubicSubmodule_eq_ten :
    Module.finrank ℝ cubicSubmodule = 10 := by
  exact finrank_form_three

/-- The untagged middle catalecticant kernel. -/
def catalecticantKernel (B : DotForm) (p : Poly) (u : RankFiveVec) :
    Submodule ℝ Poly where
  carrier :=
    {q | IsCubic q ∧
      ∀ r : Poly, IsCubic r → B (q * r) (residual p u) = 0}
  zero_mem' := by
    constructor
    · simp [IsCubic]
    · intro r _hr
      simp
  add_mem' := by
    intro q₁ q₂ hq₁ hq₂
    constructor
    · exact (MvPolynomial.totalDegree_add q₁ q₂).trans
        (max_le hq₁.1 hq₂.1)
    · intro r hr
      simp [add_mul, hq₁.2 r hr, hq₂.2 r hr]
  smul_mem' := by
    intro a q hq
    constructor
    · exact (MvPolynomial.totalDegree_smul_le a q).trans hq.1
    · intro r hr
      simp [hq.2 r hr]

@[simp] theorem mem_catalecticantKernel
    {B : DotForm} {p q : Poly} {u : RankFiveVec} :
    q ∈ catalecticantKernel B p u ↔
      IsCubic q ∧
        ∀ r : Poly, IsCubic r → B (q * r) (residual p u) = 0 := Iff.rfl

/-- The degree-tagged middle catalecticant. -/
def catalecticantMap (B : DotForm) (p : Poly) (u : RankFiveVec) :
    cubicSubmodule →ₗ[ℝ] Module.Dual ℝ cubicSubmodule where
  toFun q := {
    toFun := fun r ↦ B (q.1 * r.1) (residual p u)
    map_add' := by
      intro r s
      simp [mul_add]
    map_smul' := by
      intro a r
      simp }
  map_add' q r := by
    ext s
    simp [add_mul]
  map_smul' a q := by
    ext r
    simp

@[simp] theorem catalecticantMap_apply
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (q r : cubicSubmodule) :
    catalecticantMap B p u q r = B (q.1 * r.1) (residual p u) := rfl

theorem catalecticantMap_eq_apolarPairingAt
    (B : DotForm) (p : Poly) (u : RankFiveVec) :
    catalecticantMap B p u =
      apolarPairingAt (residualFunctional B p u) 3 3 := by
  rfl

theorem catalecticantMap_pair_comm
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (q r : cubicSubmodule) :
    catalecticantMap B p u q r = catalecticantMap B p u r q := by
  simp [mul_comm]

theorem mem_ker_catalecticantMap_iff
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {q : cubicSubmodule} :
    q ∈ LinearMap.ker (catalecticantMap B p u) ↔
      q.1 ∈ catalecticantKernel B p u := by
  constructor
  · intro hq
    constructor
    · exact q.2
    · intro r hr
      let rCubic : cubicSubmodule := ⟨r, hr⟩
      have hmap : catalecticantMap B p u q = 0 := hq
      have hval := congrArg (fun phi : Module.Dual ℝ cubicSubmodule ↦ phi rCubic) hmap
      simpa [rCubic] using hval
  · intro hq
    change catalecticantMap B p u q = 0
    ext r
    exact hq.2 r.1 r.2

theorem mem_leftApolarKernel_iff_mem_catalecticantKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {q : Form 3} :
    q ∈ leftApolarKernel (residualFunctional B p u) 3 3 ↔
      q.1 ∈ catalecticantKernel B p u := by
  rw [mem_leftApolarKernel]
  constructor
  · intro hq
    exact ⟨q.2, fun r hr ↦ hq ⟨r, hr⟩⟩
  · intro hq r
    exact hq.2 r.1 r.2

theorem singleDirection_admissible (i : Fin 5) {q : Poly}
    (hq : IsCubic q) :
    IsAdmissibleDirection (Pi.single i q : RankFiveVec) := by
  intro j
  by_cases hji : j = i
  · subst hji
    simpa using hq
  · simp [Pi.single_eq_of_ne hji, IsCubic]

theorem A_singleDirection (u : RankFiveVec) (i : Fin 5) (q : Poly) :
    A u (Pi.single i q) = u i * q := by
  classical
  unfold A
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp at hi

/-- First-order criticality puts the coordinate span in the middle kernel. -/
theorem spanU_le_catalecticantKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hfocp : IsFOCP B p u) :
    spanU u ≤ catalecticantKernel B p u := by
  refine Submodule.span_le.mpr ?_
  rintro q ⟨i, rfl⟩
  constructor
  · exact hu i
  · intro r hr
    have hdir : IsAdmissibleDirection (Pi.single i r : RankFiveVec) :=
      singleDirection_admissible i hr
    simpa [A_singleDirection] using hfocp (Pi.single i r) hdir

def spanUCubic {u : RankFiveVec} (hu : IsAdmissiblePoint u) :
    Submodule ℝ cubicSubmodule :=
  Submodule.span ℝ
    (Set.range fun i : Fin 5 ↦ (⟨u i, hu i⟩ : cubicSubmodule))

theorem spanUCubic_le_ker_catalecticantMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hfocp : IsFOCP B p u) :
    spanUCubic hu ≤ LinearMap.ker (catalecticantMap B p u) := by
  refine Submodule.span_le.mpr ?_
  rintro q ⟨i, rfl⟩
  change (⟨u i, hu i⟩ : cubicSubmodule) ∈
    LinearMap.ker (catalecticantMap B p u)
  rw [mem_ker_catalecticantMap_iff]
  exact spanU_le_catalecticantKernel hu hfocp
    (Submodule.subset_span ⟨i, rfl⟩)

theorem linearIndependent_uCubic
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u) :
    LinearIndependent ℝ
      (fun i : Fin 5 ↦ (⟨u i, hu i⟩ : cubicSubmodule)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum_poly : ∑ i : Fin 5, g i • u i = 0 := by
    have hcongr := congrArg Subtype.val hg
    simpa using hcongr
  exact Fintype.linearIndependent_iff.mp hli g hsum_poly i

theorem finrank_spanUCubic_eq_five
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u) :
    Module.finrank ℝ (spanUCubic hu) = 5 := by
  have hli' := linearIndependent_uCubic hu hli
  calc
    Module.finrank ℝ (spanUCubic hu) =
        Fintype.card (Fin 5) := finrank_span_eq_card hli'
    _ = 5 := by simp

theorem catalecticantMap_rank_le_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u) :
    Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) ≤ 5 := by
  have hspan_le := spanUCubic_le_ker_catalecticantMap hu hfocp
  have hspan_finrank := finrank_spanUCubic_eq_five hu hli
  have hker_ge : 5 ≤ Module.finrank ℝ (LinearMap.ker (catalecticantMap B p u)) := by
    rw [← hspan_finrank]
    exact Submodule.finrank_mono hspan_le
  have hnullity :=
    LinearMap.finrank_range_add_finrank_ker (catalecticantMap B p u)
  have hcubic : Module.finrank ℝ cubicSubmodule = 10 :=
    finrank_cubicSubmodule_eq_ten
  omega

theorem catalecticantMap_rank_pos_of_negative_square
    {B : DotForm} {p : Poly} {u : RankFiveVec} {q : Poly}
    (hq : IsCubic q)
    (hneg : B (q ^ 2) (residual p u) < 0) :
    0 < Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) := by
  rw [Nat.pos_iff_ne_zero]
  intro hrank_zero
  have hrange_bot : LinearMap.range (catalecticantMap B p u) = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank_zero
  let qCubic : cubicSubmodule := ⟨q, hq⟩
  have hmap_mem : catalecticantMap B p u qCubic ∈
      LinearMap.range (catalecticantMap B p u) := ⟨qCubic, rfl⟩
  have hmap_zero : catalecticantMap B p u qCubic = 0 := by
    have : catalecticantMap B p u qCubic ∈
        (⊥ : Submodule ℝ (Module.Dual ℝ cubicSubmodule)) := by
      simpa [hrange_bot] using hmap_mem
    simpa using this
  have hval_zero : B (q * q) (residual p u) = 0 := by
    have hcongr := congrArg
      (fun phi : Module.Dual ℝ cubicSubmodule ↦ phi qCubic) hmap_zero
    simpa [qCubic] using hcongr
  have : B (q ^ 2) (residual p u) = 0 := by
    simpa [pow_two] using hval_zero
  linarith

theorem catalecticantMap_rank_cases_one_to_five
    {B : DotForm} {p : Poly} {u : RankFiveVec} {q : Poly}
    (hu : IsAdmissiblePoint u)
    (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hq : IsCubic q)
    (hneg : B (q ^ 2) (residual p u) < 0) :
    Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 1 ∨
      Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 2 ∨
      Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 3 ∨
      Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 4 ∨
      Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 5 := by
  have hpos := catalecticantMap_rank_pos_of_negative_square hq hneg
  have hle := catalecticantMap_rank_le_five hu hfocp hli
  omega

theorem catalecticantMap_eq_zero_of_residual_eq_zero
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hres : residual p u = 0) :
    catalecticantMap B p u = 0 := by
  ext q r
  simp [hres]

theorem residual_ne_zero_of_catalecticantMap_rank_pos
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : 0 < Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u))) :
    residual p u ≠ 0 := by
  intro hres
  have hmap := catalecticantMap_eq_zero_of_residual_eq_zero
    (B := B) hres
  have : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 0 := by
    rw [hmap]
    simp
  omega

section ResidualFunctional

variable {B : DotForm} [Fact B.toQuadraticMap.PosDef]

/-- At a nonzero first-order critical residual, the residual functional is
strictly negative on the SOS target. -/
theorem target_dot_residual_negative
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hfocp : IsFOCP B p u)
    (hres : residual p u ≠ 0) :
    B p (residual p u) < 0 := by
  let r := residual p u
  have hsigma_zero : B (sigma u) r = 0 :=
    focp_sigma_residual_eq_zero (B := B) hfocp hu
  have hobj_ne : objective B p u ≠ 0 := by
    intro hobj
    exact hres ((objective_eq_zero_iff_residual_eq_zero (B := B)).mp hobj)
  have hobj_nonneg : 0 ≤ objective B p u := objective_nonneg (B := B) p u
  have hobj_pos : 0 < objective B p u :=
    lt_of_le_of_ne hobj_nonneg hobj_ne.symm
  have hobj_formula : objective B p u = -(B p r) := by
    subst r
    have hsigma_zero' : B (sigma u) (sigma u - p) = 0 := by
      simpa [residual] using hsigma_zero
    calc
      objective B p u = B (sigma u - p) (sigma u - p) := by
        simp [objective, residual]
      _ = B (sigma u) (sigma u - p) - B p (sigma u - p) := by
        simp only [sub_eq_add_neg, dot_add_left, dot_neg_left]
      _ = -B p (sigma u - p) := by
        rw [hsigma_zero', zero_sub]
      _ = -(B p (residual p u)) := by simp [residual]
  nlinarith

omit [Fact B.toQuadraticMap.PosDef] in
private theorem dot_finset_sum_left
    {iota : Type*} (s : Finset iota) (f : iota → Poly) (r : Poly) :
    B (∑ i ∈ s, f i) r = ∑ i ∈ s, B (f i) r := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s hi ih
    calc
      B (∑ j ∈ insert i s, f j) r =
          B (f i + ∑ j ∈ s, f j) r := by simp [hi]
      _ = B (f i) r + B (∑ j ∈ s, f j) r := by simp
      _ = B (f i) r + ∑ j ∈ s, B (f j) r := by rw [ih]
      _ = ∑ j ∈ insert i s, B (f j) r := by simp [hi]

omit [Fact B.toQuadraticMap.PosDef] in
/-- Negativity on an SOS target is witnessed by one cubic square. -/
theorem exists_negative_sos_summand
    {p : Poly} {u : RankFiveVec}
    (hp : IsSOSSextic p)
    (hneg : B p (residual p u) < 0) :
    ∃ q : Poly, IsCubic q ∧ B (q ^ 2) (residual p u) < 0 := by
  rcases hp with ⟨_hpSextic, k, qs, hqdeg, hpq⟩
  by_contra hnone
  push Not at hnone
  have hsum_nonneg :
      0 ≤ ∑ i : Fin k, B ((qs i) ^ 2) (residual p u) := by
    exact Finset.sum_nonneg (fun i _hi ↦ hnone (qs i) (hqdeg i))
  have hp_sum :
      B p (residual p u) =
        ∑ i : Fin k, B ((qs i) ^ 2) (residual p u) := by
    calc
      B p (residual p u) =
          B (∑ i : Fin k, (qs i) ^ 2) (residual p u) := by rw [hpq]
      _ = ∑ i : Fin k, B ((qs i) ^ 2) (residual p u) := by
        exact dot_finset_sum_left (B := B) Finset.univ
          (fun i : Fin k ↦ (qs i) ^ 2) (residual p u)
  have hp_nonneg : 0 ≤ B p (residual p u) := by
    rw [hp_sum]
    exact hsum_nonneg
  linarith

theorem exists_negative_sos_summand_of_nonzero_residual
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hfocp : IsFOCP B p u)
    (hres : residual p u ≠ 0) :
    ∃ q : Poly, IsCubic q ∧ B (q ^ 2) (residual p u) < 0 :=
  exists_negative_sos_summand (B := B) hp
    (target_dot_residual_negative (B := B) hu hfocp hres)

end ResidualFunctional

end TernarySextic
