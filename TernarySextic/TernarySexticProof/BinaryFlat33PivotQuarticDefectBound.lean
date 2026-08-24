import TernarySextic.TernarySexticProof.BinaryFlat33SaturatedMinorObstruction
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowElevenBudget
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The two-dimensional quartic defect of a binary `(3,3)` pivot

After choosing a nonzero scalar cofactor, the other four columns give four
independent quadratic pivot minors.  The selected degree-six obstruction of
the complete intersection `(e,g)` is a quotient of the quartic space by the
quadratic prolongation of this four-plane.  This file proves the numerical
part of that assertion: every four-plane of ternary quadrics fills at least
thirteen of the fifteen quartic directions, so its remaining defect has
dimension at most two.

This is the dimension inequality needed by the existential, socle-adapted
binary argument.  It deliberately does not assert that an arbitrarily
preselected local cofactor relation has zero obstruction.
-/

section DimensionKernels

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- A map from a space of dimension at least three to a space of dimension
at most two has a nonzero kernel vector.  This is the real-residue dimension
step in the adapted binary argument. -/
theorem exists_ne_zero_mem_ker_of_three_le_finrank_of_target_le_two
    (T : V →ₗ[ℝ] W)
    (hV : 3 ≤ Module.finrank ℝ V)
    (hW : Module.finrank ℝ W ≤ 2) :
    ∃ v : V, v ≠ 0 ∧ v ∈ LinearMap.ker T := by
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 2 :=
    (LinearMap.range T).finrank_le.trans hW
  have hnull := T.finrank_range_add_finrank_ker
  have hker : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  exact ⟨v.1, by
    intro hz
    exact hv (Subtype.ext hz), v.2⟩

/-- Two obstruction maps to two-dimensional targets still have a common
nonzero kernel on a space of dimension at least six.  Over a nonreal residue
these are the two real multiplier directions of one complex local relation. -/
theorem exists_ne_zero_mem_common_ker_of_six_le_finrank_of_targets_le_two
    (T₀ T₁ : V →ₗ[ℝ] W)
    (hV : 6 ≤ Module.finrank ℝ V)
    (hW : Module.finrank ℝ W ≤ 2) :
    ∃ v : V, v ≠ 0 ∧ v ∈ LinearMap.ker T₀ ∧
      v ∈ LinearMap.ker T₁ := by
  let T : V →ₗ[ℝ] W × W := T₀.prod T₁
  have htarget : Module.finrank ℝ (W × W) ≤ 4 := by
    rw [Module.finrank_prod]
    omega
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 4 :=
    (LinearMap.range T).finrank_le.trans htarget
  have hnull := T.finrank_range_add_finrank_ker
  have hker : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  have hvT : T v.1 = 0 := LinearMap.mem_ker.mp v.2
  refine ⟨v.1, ?_, ?_, ?_⟩
  · intro hz
    exact hv (Subtype.ext hz)
  · apply LinearMap.mem_ker.mpr
    exact congrArg Prod.fst hvT
  · apply LinearMap.mem_ker.mpr
    exact congrArg Prod.snd hvT

end DimensionKernels

/-- Four independent ternary quadrics have at least eight independent
linear multiples. -/
theorem eight_le_finrank_quadraticLinearProduct_of_finrank_four
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4) :
    8 ≤ Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 1))) := by
  obtain ⟨E, hEcard, hshadow⟩ :=
    exists_quadraticExponentSet_card_and_shadow_le_product V
  have hEfour : E.card = 4 := hEcard.trans hV
  exact (quadraticFourPivot_firstShadow_card_ge_eight E hEfour).trans
    hshadow

/-- Associativity embeds two successive linear prolongations of a quadratic
space in its direct quadratic prolongation. -/
theorem quadraticLinearLinearProduct_le_quadraticSecondProduct
    (V : Submodule ℝ (Form 2)) :
    submoduleProduct
        (submoduleProduct V (⊤ : Submodule ℝ (Form 1)))
        (⊤ : Submodule ℝ (Form 1)) ≤
      submoduleProduct V (⊤ : Submodule ℝ (Form 2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.span_induction
    (p := fun f _hf ↦
      formMul f (x.2 : Form 1) ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 2)))
    ?_ ?_ ?_ ?_ x.1.2
  · rintro _ ⟨y, rfl⟩
    have htarget : formMul (y.1 : Form 2)
        (formMul (y.2 : Form 1) (x.2 : Form 1)) ∈
        submoduleProduct V (⊤ : Submodule ℝ (Form 2)) :=
      formMul_mem_submoduleProduct y.1.2 (by simp)
    have hassoc : formMul
          (formMul (y.1 : Form 2) (y.2 : Form 1)) (x.2 : Form 1) =
        formMul (y.1 : Form 2)
          (formMul (y.2 : Form 1) (x.2 : Form 1)) := by
      apply Subtype.ext
      exact formMul_assoc (y.1 : Form 2) (y.2 : Form 1) (x.2 : Form 1)
    rwa [hassoc]
  · simp
  · intro f g _hf _hg hf hg
    rw [formMul_add_left]
    exact Submodule.add_mem _ hf hg
  · intro c f _hf hf
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ c hf

/-- The quadratic Macaulay shadow bound in the exact form used by the
binary `(3,3)` complete-intersection calculation. -/
theorem thirteen_le_finrank_quadraticSecondProduct_of_finrank_four
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4) :
    13 ≤ Module.finrank ℝ
      (submoduleProduct V (⊤ : Submodule ℝ (Form 2))) := by
  let P : Submodule ℝ (Form 3) :=
    submoduleProduct V (⊤ : Submodule ℝ (Form 1))
  have hPlower : 8 ≤ Module.finrank ℝ P :=
    eight_le_finrank_quadraticLinearProduct_of_finrank_four V hV
  have hPupper : Module.finrank ℝ P ≤ 10 := by
    simpa [finrank_form_three] using P.finrank_le
  have hPP : 13 ≤ Module.finrank ℝ
      (submoduleProduct P (⊤ : Submodule ℝ (Form 1))) := by
    interval_cases hdim : Module.finrank ℝ P
    · exact finrank_submoduleProduct_cubic_linears_ge_thirteen_of_finrank_eight
        P hdim
    · exact (finrank_submoduleProduct_cubic_linears_ge_fourteen_of_finrank_nine
        P hdim).trans' (by omega)
    · have hPtop : P = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        simpa [finrank_form_three] using hdim
      rw [hPtop, submoduleProduct_top_eq_top, finrank_top,
        finrank_form_four]
      omega
  exact hPP.trans (Submodule.finrank_mono
    (quadraticLinearLinearProduct_le_quadraticSecondProduct V))

/-- Equivalently, the quartic quotient left by four independent quadrics
has real dimension at most two. -/
theorem finrank_quotient_quadraticSecondProduct_le_two_of_finrank_four
    (V : Submodule ℝ (Form 2))
    (hV : Module.finrank ℝ V = 4) :
    Module.finrank ℝ
        (Form 4 ⧸ submoduleProduct V (⊤ : Submodule ℝ (Form 2))) ≤ 2 := by
  let Q : Submodule ℝ (Form 4) :=
    submoduleProduct V (⊤ : Submodule ℝ (Form 2))
  have hQlower : 13 ≤ Module.finrank ℝ Q :=
    thirteen_le_finrank_quadraticSecondProduct_of_finrank_four V hV
  have hdim := Q.finrank_quotient_add_finrank
  rw [finrank_form_four] at hdim
  change Module.finrank ℝ (Form 4 ⧸ Q) ≤ 2
  omega

/-- Specialization to the four quadratic-scalar minors obtained from a
nonzero last scalar pivot in an independent `(1,3)` presentation. -/
theorem finrank_quotient_binaryFlat33PivotMinorQuartics_le_two
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    Module.finrank ℝ
        (Form 4 ⧸
          submoduleProduct
            (Submodule.span ℝ
              (Set.range (quadraticScalarPivotMinorFamily a c)))
            (⊤ : Submodule ℝ (Form 2))) ≤ 2 := by
  apply finrank_quotient_quadraticSecondProduct_le_two_of_finrank_four
  rw [finrank_span_eq_card
    (quadraticScalarPivotMinorFamily_linearIndependent
      u e g a c hu hc hdecomp)]
  simp

/-! ## The fixed thirteen-dimensional block in `L (I_Z)_3` -/

/-- The cubic part of the complete-intersection ideal `(e,g)`. -/
def binaryFlat33CompleteIntersectionCubicSpace
    (e : Form 1) (g : Form 3) : Submodule ℝ (Form 3) :=
  submoduleProduct (ℝ ∙ e) (⊤ : Submodule ℝ (Form 2)) ⊔ ℝ ∙ g

/-- The four-plane of quadratic minors at the last scalar pivot. -/
def binaryFlat33PivotMinorSpace
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range (quadraticScalarPivotMinorFamily a c))

/-- Multiplying the quartic prolongation of the pivot-minor four-plane by
`e²` lands in `L (I_Z)_3`.  Together with the preceding codimension-two
bound, this is the fixed block in the explicit `(e,g)` division argument. -/
theorem binaryFlat33_eSq_pivotMinorQuartics_mem_factorCubicKernelProduct
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g)
    (f : Form 4)
    (hf : f ∈ submoduleProduct (binaryFlat33PivotMinorSpace a c)
      (⊤ : Submodule ℝ (Form 2))) :
    formMul (formMul e e) f ∈
      submoduleProduct
        (Submodule.span ℝ (Set.range u))
        (binaryFlat33CompleteIntersectionCubicSpace e g) := by
  let L : Submodule ℝ (Form 3) := Submodule.span ℝ (Set.range u)
  let K : Submodule ℝ (Form 3) :=
    binaryFlat33CompleteIntersectionCubicSpace e g
  have hpivotAll : ∀ j : Fin 5,
      formMul e (quadraticScalarCofactorMinor a c j 4) ∈ L := by
    intro j
    have hui (j : Fin 5) : u j ∈ L :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [show formMul e (quadraticScalarCofactorMinor a c j 4) =
        c 4 • u j - c j • u 4 by
      apply Subtype.ext
      simp [quadraticScalarCofactorMinor, hdecomp, formMul,
        MvPolynomial.smul_eq_C_mul]
      ring]
    exact L.sub_mem (L.smul_mem _ (hui j)) (L.smul_mem _ (hui 4))
  have hpivot : ∀ i : Fin 4,
      formMul e (quadraticScalarPivotMinorFamily a c i) ∈ L := by
    intro i
    fin_cases i
    · simpa [quadraticScalarPivotMinorFamily] using hpivotAll (0 : Fin 5)
    · simpa [quadraticScalarPivotMinorFamily] using hpivotAll (1 : Fin 5)
    · simpa [quadraticScalarPivotMinorFamily] using hpivotAll (2 : Fin 5)
    · simpa [quadraticScalarPivotMinorFamily] using hpivotAll (3 : Fin 5)
  have hePivot : ∀ b : Form 2, b ∈ binaryFlat33PivotMinorSpace a c →
      formMul e b ∈ L := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
        obtain ⟨i, rfl⟩ := hb
        exact hpivot i
    | zero => simp
    | add x y _hx _hy hx hy =>
        rw [formMul_add_right]
        exact L.add_mem hx hy
    | smul r x _hx hx =>
        rw [formMul_smul_right]
        exact L.smul_mem r hx
  have heQuad : ∀ q : Form 2, formMul e q ∈ K := by
    intro q
    apply Submodule.mem_sup_left
    exact formMul_mem_submoduleProduct
      (Submodule.mem_span_singleton_self e) Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨z, rfl⟩ := hz
      have hprod : formMul (formMul e (z.1 : Form 2))
          (formMul e (z.2 : Form 2)) ∈ submoduleProduct L K :=
        formMul_mem_submoduleProduct (hePivot z.1 z.1.2)
          (heQuad (z.2 : Form 2))
      have hassoc : formMul (formMul e e)
          (formMul (z.1 : Form 2) (z.2 : Form 2)) =
          formMul (formMul e (z.1 : Form 2))
            (formMul e (z.2 : Form 2)) := by
        apply Subtype.ext
        simp only [formMul]
        ring
      rwa [hassoc]
  | zero => simp
  | add x y _hx _hy hx hy =>
      rw [formMul_add_right]
      exact (submoduleProduct L K).add_mem hx hy
  | smul r x _hx hx =>
      rw [formMul_smul_right]
      exact (submoduleProduct L K).smul_mem r hx

/-- The fixed `e²` block retains all thirteen pivot-quartic directions. -/
theorem thirteen_le_finrank_binaryFlat33_eSq_pivotMinorQuarticBlock
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0) (he : e ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    13 ≤ Module.finrank ℝ
      ((submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2))).map
          (formMulLeft (formMul e e))) := by
  let V := binaryFlat33PivotMinorSpace a c
  let Q := submoduleProduct V (⊤ : Submodule ℝ (Form 2))
  have hV : Module.finrank ℝ V = 4 := by
    calc
      Module.finrank ℝ V = Fintype.card (Fin 4) := by
        dsimp only [V, binaryFlat33PivotMinorSpace]
        exact finrank_span_eq_card
          (quadraticScalarPivotMinorFamily_linearIndependent
            u e g a c hu hc hdecomp)
      _ = 4 := by simp
  have hQ : 13 ≤ Module.finrank ℝ Q :=
    thirteen_le_finrank_quadraticSecondProduct_of_finrank_four V hV
  have heSq : formMul e e ≠ 0 := by
    intro hzero
    apply he
    apply formMulRight_injective he
    simpa using hzero
  have hinj : Function.Injective
      ((formMulLeft (b := 4) (formMul e e)).domRestrict Q) := by
    intro x y hxy
    apply Subtype.ext
    exact formMulLeft_injective heSq hxy
  have hdim : Module.finrank ℝ
      (Q.map (formMulLeft (b := 4) (formMul e e))) =
        Module.finrank ℝ Q := by
    rw [show Q.map (formMulLeft (b := 4) (formMul e e)) =
        LinearMap.range
          ((formMulLeft (b := 4) (formMul e e)).domRestrict Q) by
      exact (LinearMap.range_domRestrict _ _).symm]
    exact LinearMap.finrank_range_of_inj hinj
  change 13 ≤ Module.finrank ℝ
    (Q.map (formMulLeft (b := 4) (formMul e e)))
  rw [hdim]
  exact hQ

/-- The whole fixed thirteen-dimensional block is contained in the desired
factor-times-complete-intersection-cubic product. -/
theorem binaryFlat33_eSq_pivotMinorQuarticBlock_le_factorCubicKernelProduct
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    (submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2))).map
          (formMulLeft (formMul e e)) ≤
      submoduleProduct
        (Submodule.span ℝ (Set.range u))
        (binaryFlat33CompleteIntersectionCubicSpace e g) := by
  rintro _ ⟨f, hf, rfl⟩
  exact binaryFlat33_eSq_pivotMinorQuartics_mem_factorCubicKernelProduct
    u e g a c hdecomp f hf

end TernarySextic
