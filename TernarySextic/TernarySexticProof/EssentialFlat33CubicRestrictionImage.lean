import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity
import TernarySextic.TernarySexticProof.EssentialFlat33DegreeFourHilbertBurch

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The automatic inclusion in essential cubic restriction

Primitive Hilbert--Burch exactness shows that restriction of an honest
degree-six factor relation is automatically a relation of the augmented
cofactor matrix.  Thus blueprint Lemma 3.2 only has to prove the reverse
inclusion: every augmented relation on the length-three scheme is honest. -/

/-- Under the actual flat `(3,3)` presentation hypotheses, every honest
cubic factor-syzygy class is an augmented factor relation.  This is the
unconditional direction of the desired image equality. -/
theorem flatCubicSyzygyClassSpace_le_essentialFlat33AugmentedFactorRelationSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s) :
    flatCubicSyzygyClassSpace hflat u hu ≤
      essentialFlat33AugmentedFactorRelationSpace hflat a s := by
  let lambda := residualFunctional B p u
  let q : Fin 3 → Form 2 := degreeTwoApolarQuadrics33 lambda h2
  rintro _ ⟨c, hc, rfl⟩
  have hcRel : indexedFormMulMap
      (admissiblePointCubics u hu) c = 0 :=
    LinearMap.mem_ker.mp hc
  let row : Fin 3 → Form 4 := fun j ↦
    ∑ i : Fin 5, formMul (c i) (a i j)
  have hrowRel : indexedFormMulMap q row = 0 := by
    apply Subtype.ext
    have hcVal := congrArg Subtype.val hcRel
    simp only [indexedFormMulMap_apply, Submodule.coe_sum,
      formMul_val, Submodule.coe_zero] at hcVal ⊢
    simp only [ha, Submodule.coe_sum, formMul_val] at hcVal
    simp [row, q, Fin.sum_univ_succ] at hcVal ⊢
    linear_combination hcVal
  obtain ⟨b, hb⟩ :=
    exists_cubic_hilbertBurch_coefficients_of_quartic_relation_33
      lambda h1 h2 s hs row hrowRel
  let c7 : Fin 7 → Form 3 := ![c 0, c 1, c 2, c 3, c 4, b 0, b 1]
  have hc7row : ∀ j : Fin 3,
      ∑ i : Fin 7, formMul (c7 i)
        (essentialFlat33AugmentedColumns a s i j) = 0 := by
    intro j
    apply Subtype.ext
    have hbj := congrArg Subtype.val (hb j)
    simp [row, formMul, Fin.sum_univ_succ] at hbj
    simp [c7, essentialFlat33AugmentedColumns, formMul,
      Fin.sum_univ_succ]
    linear_combination hbj
  let k : Fin 7 → FlatOperatorAlgebra hflat :=
    fun i ↦ flatRhoThree hflat (c7 i)
  have hk : k ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) := by
    apply LinearMap.mem_ker.mpr
    funext j
    exact
      sum_flatRhoThree_mul_flatRhoOne_eq_zero_of_sum_formMul_eq_zero
        hflat c7 (fun i ↦ essentialFlat33AugmentedColumns a s i j)
          (hc7row j)
  refine ⟨k, hk, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- With primitive Hilbert--Burch exactness discharged, cubic restriction
surjectivity is precisely equality between the honest factor-syzygy image and
the augmented relation image on the length-three flat scheme. -/
theorem essentialFlat33_cubicRestrictionSurjectivity_iff_classSpace_eq_relationSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s) :
    HasEssentialFlat33CubicRestrictionSurjectivity hu ell hflat a s ↔
      flatCubicSyzygyClassSpace hflat u hu =
        essentialFlat33AugmentedFactorRelationSpace hflat a s := by
  have hhonest :=
    flatCubicSyzygyClassSpace_le_essentialFlat33AugmentedFactorRelationSpace
      hu h1 h2 ell hflat a ha s hs
  constructor
  · intro hsurj
    apply le_antisymm hhonest
    rintro _ ⟨k, hk, rfl⟩
    exact hsurj k hk
  · intro heq k hk
    rw [heq]
    exact ⟨k, hk, rfl⟩

end TernarySextic
