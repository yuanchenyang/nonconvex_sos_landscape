import TernarySextic.TernarySexticProof.Presentation
import TernarySextic.TernarySexticProof.ProjectivePresentation
import TernarySextic.TernarySexticProof.Catalecticant

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

theorem residual_eq_zero_of_apolarInterpolationPresentation
    {B : DotForm} [Fact B.toQuadraticMap.PosDef]
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (P : ApolarInterpolationPresentation B p u) :
    residual p u = 0 := by
  by_contra hres
  obtain ⟨q, hq, hneg⟩ :=
    exists_negative_sos_summand_of_nonzero_residual
      (B := B) hu hp hsocp.1 hres
  have hnonneg := P.residualCatalecticantNonnegative hsocp q hq
  linarith

theorem residual_eq_zero_of_nonempty_apolarInterpolationPresentation
    {B : DotForm} [Fact B.toQuadraticMap.PosDef]
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (P : Nonempty (ApolarInterpolationPresentation B p u)) :
    residual p u = 0 := by
  exact P.elim fun data ↦
    residual_eq_zero_of_apolarInterpolationPresentation hu hp hsocp data

theorem residual_eq_zero_of_gradedApolarInterpolationPresentation
    {B : DotForm} [Fact B.toQuadraticMap.PosDef]
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (P : GradedApolarInterpolationPresentation B p u) :
    residual p u = 0 := by
  by_contra hres
  obtain ⟨q, hq, hneg⟩ :=
    exists_negative_sos_summand_of_nonzero_residual
      (B := B) hu hp hsocp.1 hres
  let qForm : Form 3 := ⟨q, hq⟩
  have hnonneg := P.residualCatalecticantNonnegative hsocp qForm
  exact (not_lt_of_ge hnonneg) (by simpa [qForm] using hneg)

theorem residual_eq_zero_of_nonempty_gradedApolarInterpolationPresentation
    {B : DotForm} [Fact B.toQuadraticMap.PosDef]
    {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hp : IsSOSSextic p)
    (hsocp : IsSOCP B p u)
    (P : Nonempty (GradedApolarInterpolationPresentation B p u)) :
    residual p u = 0 := by
  exact P.elim fun data ↦
    residual_eq_zero_of_gradedApolarInterpolationPresentation hu hp hsocp data

end TernarySextic
