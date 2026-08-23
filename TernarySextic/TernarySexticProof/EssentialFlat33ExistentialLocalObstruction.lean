import TernarySextic.TernarySexticProof.EssentialFlat33SelectedObstructionQuotient
import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCofactorProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Existential local relations and their degree-six obstruction

The blueprint does not prescribe a particular local conormal relation.  The
correct finite-dimensional problem is to find *some* visible relation on
which the degree-six obstruction vanishes.  This file therefore replaces the
earlier fixed-choice diagnostic by two linear maps on the whole local
relation space: residue projection detects visibility, while the obstruction
map records the three flat-basis products in
`(I_Z)_3^2 / (L (I_Z)_3)`.

The final dimension criterion is deliberately stated with the actual rank of
the simultaneous obstruction map.  Bounding only the scalar quotient by one
gives the a priori real bound three; improving this to one at a real residue
(and two at a nonreal residue) is the remaining socle-scalar dependence
lemma, not a formal consequence of the quotient dimension alone. -/

open scoped BigOperators

/-- A fixed linear section of coordinatewise cubic restriction. -/
def flatRhoThreeVectorSection
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ] (Fin 5 → Form 3) := by
  letI : Module.Free ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (Fin 5 → FlatOperatorAlgebra hflat)
  exact Classical.choose
    ((flatRhoThreeVector hflat).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (flatRhoThreeVector_surjective hflat)))

theorem flatRhoThreeVectorSection_spec
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    (flatRhoThreeVector hflat).comp (flatRhoThreeVectorSection hflat) =
      LinearMap.id := by
  letI : Module.Free ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (Fin 5 → FlatOperatorAlgebra hflat)
  exact Classical.choose_spec
    ((flatRhoThreeVector hflat).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (flatRhoThreeVector_surjective hflat)))

@[simp] theorem flatRhoThreeVector_section_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    flatRhoThreeVector hflat (flatRhoThreeVectorSection hflat d) = d := by
  have h := LinearMap.congr_fun (flatRhoThreeVectorSection_spec hflat) d
  exact h

/-- The three degree-six obstruction classes of a flat coefficient vector.
Vanishing means that all three canonical flat-basis multiples lift to honest
cubic coefficient syzygies. -/
def essentialFlat33FinBasisFactorProductObstructionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 3 → EssentialFlat33SelectedFactorKernelQuotient hu ell hflat) :=
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let lift := flatRhoThreeVectorSection hflat
  {
    toFun := fun d j ↦ J.mkQ (T (lift (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i)))
    map_add' := by
      intro d e
      funext j
      have hvec : (fun i ↦
          flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
            (d + e) i) =
          (fun i ↦ flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
            d i) +
          (fun i ↦ flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
            e i) := by
        funext i
        simp only [Pi.add_apply, mul_add]
      rw [hvec, map_add, map_add, map_add]
      rfl
    map_smul' := by
      intro r d
      funext j
      have hvec : (fun i ↦
          flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
            (r • d) i) =
          r • (fun i ↦
            flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i) := by
        funext i
        change
          flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
              (algebraMap ℝ (FlatOperatorAlgebra hflat) r * d i) =
            algebraMap ℝ (FlatOperatorAlgebra hflat) r *
              (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i)
        calc
          _ = (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
                algebraMap ℝ (FlatOperatorAlgebra hflat) r) * d i :=
            (mul_assoc _ _ _).symm
          _ = (algebraMap ℝ (FlatOperatorAlgebra hflat) r *
                flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j) * d i := by
            rw [mul_comm
              (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)]
          _ = _ := mul_assoc _ _ _
      rw [hvec, map_smul, map_smul, map_smul]
      rfl }

/-- The simultaneous obstruction map has exactly the universal cubic
syzygy module as its kernel. -/
theorem mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    d ∈ LinearMap.ker
        (essentialFlat33FinBasisFactorProductObstructionMap
          hu ell hflat h2) ↔
      d ∈ universalFlatCubicSyzygySubmodule hflat u hu := by
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  constructor
  · intro hd
    apply mem_universalFlatCubicSyzygySubmodule_of_span_mul_mem
      hu ell hflat
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2)
      (span_flatOperatorAlgebraFinBasisOfHilbertValue_eq_top hflat h2)
    intro j
    let c := flatRhoThreeVectorSection hflat (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i)
    have hdj := congrFun (LinearMap.mem_ker.mp hd) j
    have hcProduct : indexedFormMulMap (admissiblePointCubics u hu) c ∈ J := by
      apply (Submodule.Quotient.mk_eq_zero J).mp
      simpa [essentialFlat33FinBasisFactorProductObstructionMap, J, T, c]
        using hdj
    have hcClass :=
      (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
        hu ell hflat c).mpr hcProduct
    simpa [c] using hcClass
  · intro hd
    apply LinearMap.mem_ker.mpr
    funext j
    let c := flatRhoThreeVectorSection hflat (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * d i)
    have hcClass : flatRhoThreeVector hflat c ∈
        flatCubicSyzygyClassSpace hflat u hu := by
      simpa [c] using
        hd (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
    have hcProduct :=
      (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
        hu ell hflat c).mp hcClass
    change J.mkQ (T c) = 0
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    simpa [essentialFlat33FinBasisFactorProductObstructionMap, J, T, c]
      using hcProduct

/-- The simultaneous obstruction has three coordinates in the scalar
degree-six quotient.  Thus its rank is at most three times the quotient
dimension, independently of the local relation space. -/
theorem finrank_range_essentialFlat33FinBasisFactorProductObstructionMap_le_three_mul_quotient
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    Module.finrank ℝ
        (LinearMap.range
          (essentialFlat33FinBasisFactorProductObstructionMap
            hu ell hflat h2)) ≤
      3 * Module.finrank ℝ
        (EssentialFlat33SelectedFactorKernelQuotient hu ell hflat) := by
  let Q := EssentialFlat33SelectedFactorKernelQuotient hu ell hflat
  letI finiteQ : Module.Finite ℝ Q :=
    Module.Finite.of_surjective
      (Submodule.mkQ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat))))
      (Submodule.mkQ_surjective _)
  letI freeQ : Module.Free ℝ Q := Module.Free.of_divisionRing ℝ Q
  letI finitePi : Module.Finite ℝ (Fin 3 → Q) := Module.Finite.pi
  have hle := Submodule.finrank_le
    (LinearMap.range
      (essentialFlat33FinBasisFactorProductObstructionMap
        hu ell hflat h2))
  have hpi : Module.finrank ℝ (Fin 3 → Q) =
      3 * Module.finrank ℝ Q := by
    rw [Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_three]
    omega
  simpa [Q, hpi] using hle

/-- The augmented flat row map, with only its underlying real-linear
structure retained. -/
def essentialFlat33AugmentedFlatRelationMapReal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    (Fin 7 → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin 3 → FlatOperatorAlgebra hflat) where
  toFun := essentialFlat33AugmentedFlatRelationMap hflat a s
  map_add' := by intros; exact map_add _ _ _
  map_smul' := by
    intro r z
    funext j
    change (∑ i : Fin 7,
      (algebraMap ℝ (FlatOperatorAlgebra hflat) r * z i) *
        flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j)) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) r *
        (∑ i : Fin 7, z i *
          flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

/-- Algebra-valued augmented vectors whose three row values vanish at one
maximal residue. -/
def essentialFlat33LocalAugmentedRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Fin 7 → FlatOperatorAlgebra hflat) :=
  (Submodule.pi Set.univ (fun _ : Fin 3 ↦
    maximalIdealRealSubmodule m)).comap
    (essentialFlat33AugmentedFlatRelationMapReal hflat a s)

theorem mem_essentialFlat33LocalAugmentedRelationSpace_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 7 → FlatOperatorAlgebra hflat) :
    z ∈ essentialFlat33LocalAugmentedRelationSpace hflat a s m ↔
      ∀ j : Fin 3,
        essentialFlat33AugmentedFlatRelationMap hflat a s z j ∈ m.asIdeal := by
  rw [essentialFlat33LocalAugmentedRelationSpace]
  constructor
  · intro hz j
    exact hz j (Set.mem_univ j)
  · intro hz j _hj
    exact hz j

/-- The invisible part of the local relation space: all five factor
coordinates also vanish at the chosen residue. -/
def essentialFlat33InvisibleLocalAugmentedRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Fin 7 → FlatOperatorAlgebra hflat) :=
  essentialFlat33LocalAugmentedRelationSpace hflat a s m ⊓
    Submodule.pi (Set.range factorColumnEmbedding)
      (fun _ : Fin 7 ↦ maximalIdealRealSubmodule m)

theorem mem_invisibleLocalAugmentedRelationSpace_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (z : Fin 7 → FlatOperatorAlgebra hflat) :
    z ∈ essentialFlat33InvisibleLocalAugmentedRelationSpace hflat a s m ↔
      z ∈ essentialFlat33LocalAugmentedRelationSpace hflat a s m ∧
        maximalResidueVector m
          (essentialFlat33AugmentedFactorPart z) = 0 := by
  rw [essentialFlat33InvisibleLocalAugmentedRelationSpace, Submodule.mem_inf]
  constructor
  · rintro ⟨hz, hinvis⟩
    refine ⟨hz, ?_⟩
    funext i
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr
    exact hinvis (factorColumnEmbedding i) ⟨i, rfl⟩
  · rintro ⟨hz, hinvis⟩
    refine ⟨hz, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi := congrFun hinvis i
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hi

/-- The invisible subspace, now regarded inside the local relation space
itself. -/
def essentialFlat33InvisibleLocalRelationPart
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (essentialFlat33LocalAugmentedRelationSpace hflat a s m) :=
  (essentialFlat33InvisibleLocalAugmentedRelationSpace hflat a s m).comap
    (essentialFlat33LocalAugmentedRelationSpace hflat a s m).subtype

/-- The obstruction map restricted to socle-localized local relations. -/
def flatLeftMulVectorReal
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {n : ℕ} (sigma : FlatOperatorAlgebra hflat) :
    (Fin n → FlatOperatorAlgebra hflat) →ₗ[ℝ]
      (Fin n → FlatOperatorAlgebra hflat) where
  toFun z i := sigma * z i
  map_add' := by
    intro x y
    funext i
    exact mul_add _ _ _
  map_smul' := by
    intro r x
    funext i
    change sigma *
        (algebraMap ℝ (FlatOperatorAlgebra hflat) r * x i) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) r * (sigma * x i)
    calc
      _ = (sigma * algebraMap ℝ (FlatOperatorAlgebra hflat) r) * x i :=
        (mul_assoc _ _ _).symm
      _ = (algebraMap ℝ (FlatOperatorAlgebra hflat) r * sigma) * x i := by
        rw [mul_comm sigma]
      _ = _ := mul_assoc _ _ _

def essentialFlat33SocleLocalObstructionMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    essentialFlat33LocalAugmentedRelationSpace hflat a s m
      →ₗ[ℝ] (Fin 3 →
        EssentialFlat33SelectedFactorKernelQuotient hu ell hflat) :=
  (essentialFlat33FinBasisFactorProductObstructionMap hu ell hflat h2).comp
    ((essentialFlat33AugmentedFactorPartReal hflat).comp
      ((flatLeftMulVectorReal sigma).comp
        (essentialFlat33LocalAugmentedRelationSpace hflat a s m).subtype))

/-- The subspace of local augmented relations whose socle-localized factor
part satisfies all three fixed-basis degree-six corrections. -/
def essentialFlat33GoodSocleLocalRelationSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    Submodule ℝ (essentialFlat33LocalAugmentedRelationSpace hflat a s m) :=
  LinearMap.ker
    (essentialFlat33SocleLocalObstructionMap
      hu ell hflat h2 a s m sigma)

/-- Exact existential obstruction criterion: at every socle localization,
the good-relation kernel is not contained in the invisible subspace. -/
def HasEssentialFlat33VisibleGoodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      ¬ essentialFlat33GoodSocleLocalRelationSpace
          hu ell hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m

/-- A visible element of the good local kernel gives exactly the selected
socle-local cubic lifting input. -/
theorem essentialFlat33_socleSelectedLifts_of_visibleGoodLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hgood : HasEssentialFlat33VisibleGoodSocleLocalRelation
      hu ell hflat h2 a s) :
    HasEssentialFlat33SocleSelectedCubicRestrictionLifts
      hu ell hflat a s := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  intro m sigma hsigma hsigmaSocle
  obtain ⟨z, hzGood, hzVisible⟩ :=
    SetLike.not_le_iff_exists.mp (hgood m sigma hsigma hsigmaSocle)
  refine ⟨z.1, ⟨?_, ?_⟩, ?_⟩
  · exact (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m z.1).mp z.2
  · intro hzero
    apply hzVisible
    exact (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m z.1).mpr ⟨z.2, hzero⟩
  · apply
      (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
        hu ell hflat h2
        (essentialFlat33AugmentedFactorPart (sigma • z.1))).mp
    apply LinearMap.mem_ker.mpr
    simpa [essentialFlat33GoodSocleLocalRelationSpace,
      essentialFlat33SocleLocalObstructionMap] using
      (LinearMap.mem_ker.mp hzGood)

/-- A generic two-map dimension count.  If a space is larger than the
obstruction rank plus the invisible kernel, some obstruction-free vector is
visible. -/
theorem exists_mem_ker_ne_ker_of_finrank_gt_range_add_ker
    {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q]
    (O : V →ₗ[K] Q) (I : Submodule K V)
    (hmono : LinearMap.ker O ≤ I →
      Module.finrank K (LinearMap.ker O) ≤ Module.finrank K I)
    (hnull : Module.finrank K (LinearMap.range O) +
      Module.finrank K (LinearMap.ker O) = Module.finrank K V)
    (hdim : Module.finrank K V >
      Module.finrank K (LinearMap.range O) +
        Module.finrank K I) :
    ∃ x : V, O x = 0 ∧ x ∉ I := by
  have hnot : ¬ LinearMap.ker O ≤ I := by
    intro hle
    have hmono' := hmono hle
    omega
  obtain ⟨x, hxO, hxP⟩ := SetLike.not_le_iff_exists.mp hnot
  exact ⟨x, LinearMap.mem_ker.mp hxO, hxP⟩

/-- Rank-level form of the exact existential local obstruction criterion,
restricted to genuine gcd-free essential Hilbert--Burch presentations. -/
def HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      HasHilbertBurchMinors33 (residualFunctional B p u) h2 s →
      HasEssentialFlat33VisibleGoodSocleLocalRelation
        hu ell hflat h2 a s

theorem hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
    (hgood :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  exact essentialFlat33_socleSelectedLifts_of_visibleGoodLocalRelation
    hu ell hflat h2 a s
    (hgood B p u hu hfocp hli hgcdFree hrank h1
      ell hflat h2 h3 a s ha hs)

/-- Clean rank-three endpoint using the exact noncontainment of the good
local obstruction kernel in the invisible relation subspace. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hessentialSelected :
      HasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts :=
    hasGcdFreeRankThreeEssentialSocleSelectedCubicRestrictionLifts_of_visibleGoodLocalRelation
      hessential
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleSelectedProductUpgrade
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · exact
        essentialFlat33_nonzeroUniversalResidues_of_gcdFreeSelectedTheorem
          hessentialSelected hsymm hu hsocp hli hgcdFree hrank h1 h2 h3
            ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
      hbinary hessential)

end TernarySextic
