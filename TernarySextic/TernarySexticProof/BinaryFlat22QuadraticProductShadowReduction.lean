import TernarySextic.TernarySexticProof.BinaryFlat22ConormalCodimension
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # The low-shadow reduction for the flat `(2,2)` product estimate

Let `L` be the span of the five factor cubics.  The degree-five estimate
which remains in rank two only has to be studied when the linear shadow
`L S₁` has dimension ten or eleven.  Indeed, the general ternary shadow
bound gives dimension at least nine, and its unique dimension-nine equality
case has a common linear factor.  The gcd-free hypothesis excludes that
case.

This module records the reduction independently of the later normalized
complete-intersection calculation.  In particular, subsequent arguments
may split only on the two genuinely small shadows rather than on arbitrary
five-dimensional cubic subspaces.
-/

/-- The cubic span of an admissible five-tuple. -/
def rankFiveFactorCubicSpan (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    Submodule ℝ (Form 3) :=
  Submodule.span ℝ (Set.range (admissiblePointCubics u hu))

/-- Independent raw polynomial factors give a five-dimensional tagged
cubic span. -/
theorem finrank_rankFiveFactorCubicSpan_eq_five
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u) :
    Module.finrank ℝ (rankFiveFactorCubicSpan u hu) = 5 := by
  rw [rankFiveFactorCubicSpan,
    finrank_span_eq_card (admissiblePointCubics_linearIndependent hu hli)]
  simp

/-- A common factor of the tagged cubic span is a common factor of the raw
five-tuple. -/
theorem factorCubicsHaveCommonLinearFactor_of_factorCubicSpan
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hcommon : CubicSubspaceHasCommonLinearFactor
      (rankFiveFactorCubicSpan u hu)) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨ell, hell, hfactor⟩ := hcommon
  choose a ha using fun i : Fin 5 ↦
    hfactor (admissiblePointCubics u hu i)
      (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨ell, a, ?_, ?_⟩
  · intro hellVal
    exact hell (Subtype.ext hellVal)
  · intro i
    exact congrArg Subtype.val (ha i)

/-- The linear shadow of five independent gcd-free factor cubics has
dimension at least ten.  Thus the only minimal ternary shadow, of dimension
nine, is unavailable in the rank-two branch. -/
theorem ten_le_finrank_rankFiveFactorCubicLinearShadow
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    10 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) := by
  have hL : Module.finrank ℝ (rankFiveFactorCubicSpan u hu) = 5 :=
    finrank_rankFiveFactorCubicSpan_eq_five hu hli
  have hlower : 9 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) :=
    finrank_submoduleProduct_cubic_linears_ge_nine_of_finrank_five
      (rankFiveFactorCubicSpan u hu) hL
  by_contra hsmall
  have hupper : Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) ≤ 9 := by
    omega
  have heq : Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (⊤ : Submodule ℝ (Form 1))) = 9 := by
    omega
  exact hgcdFree
    (factorCubicsHaveCommonLinearFactor_of_factorCubicSpan hu
      (cubicSubspace_hasCommonLinearFactor_of_finrank_five_product_nine
        (rankFiveFactorCubicSpan u hu) hL heq))

/-- Exact numerical trichotomy left by the preceding sharp shadow bound.
Only the first two cases require a low-shadow normalized calculation. -/
theorem rankFiveFactorCubicLinearShadow_eq_ten_or_eleven_or_twelve_le
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (⊤ : Submodule ℝ (Form 1))) = 10 ∨
      Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (⊤ : Submodule ℝ (Form 1))) = 11 ∨
      12 ≤ Module.finrank ℝ
          (submoduleProduct (rankFiveFactorCubicSpan u hu)
            (⊤ : Submodule ℝ (Form 1))) := by
  have hlower :=
    ten_le_finrank_rankFiveFactorCubicLinearShadow hu hli hgcdFree
  omega

end TernarySextic
