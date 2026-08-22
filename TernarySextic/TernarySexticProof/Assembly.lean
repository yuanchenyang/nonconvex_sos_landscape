import TernarySextic.TernarySexticProof.CommonFactorNormalForm
import TernarySextic.TernarySexticProof.GcdFreeRankCases
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveAssembly

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- With the common-factor branch unconditional, the public theorem is
reduced exactly to the five possible positive ranks of the independent,
gcd-free middle catalecticant. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_gcdFree_rank_cases
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4)
    (h5 : HasGcdFreeRankResolutionTheorem 5) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_commonFactor_and_rank_cases
    commonFactorResolution h1 h2 h3 h4 h5

/-- The rank-five branch is closed by the flat `(5,5)` interpolation
calculation together with the five-dimensional cubic Gotzmann equality, so
only ranks one through four remain. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_rank_cases_le_four
    (h1 : HasGcdFreeRankResolutionTheorem 1)
    (h2 : HasGcdFreeRankResolutionTheorem 2)
    (h3 : HasGcdFreeRankResolutionTheorem 3)
    (h4 : HasGcdFreeRankResolutionTheorem 4) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_gcdFree_rank_cases
    h1 h2 h3 h4 gcdFreeRankResolution_five

end TernarySextic
