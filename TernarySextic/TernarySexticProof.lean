import TernarySextic.TernarySexticProof.Assembly

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-
The structural Hilbert branches and the real/nonreal local persistence
arguments are assembled in `TernarySextic/TernarySexticProof/`.
-/

theorem ternarySextic_rankFive_no_spurious_socp :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_binaryCanonicalPersistence
    gcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence

end TernarySextic
