import TernarySextic.TernarySexticProof.FlatRankOnePointIdeal
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # An adapted linear basis at a rank-one flat point

The two equations of the residual point, followed by the Lefschetz form,
give a basis of the three-dimensional linear-form space.  This is the
coordinate system needed to turn the remaining rank-one local-generator
calculation into a finite binary jet calculation. -/

/-- The ordered family consisting of the two point equations and the
Lefschetz form. -/
def rankOneAdaptedLinearFamily
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : RankOneLinearKernelBasis hflat) : Fin 3 → Form 1 :=
  Fin.snoc (fun i : Fin 2 ↦ (D.linear i : Form 1)) ell

/-- The adapted three-term family is linearly independent. -/
theorem rankOneAdaptedLinearFamily_linearIndependent
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 1)
    (D : RankOneLinearKernelBasis hflat) :
    LinearIndependent ℝ (rankOneAdaptedLinearFamily D) := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Nontrivial (FlatOperatorAlgebra hflat) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_flatOperatorAlgebra hflat, h2]
      norm_num)
  letI : NeZero (1 : FlatOperatorAlgebra hflat) := NeZero.one
  have hspanLe : Submodule.span ℝ
      (Set.range (fun i : Fin 2 ↦ (D.linear i : Form 1))) ≤
      LinearMap.ker (flatRhoOne hflat) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (D.linear i).2
  have hellNot : ell ∉ Submodule.span ℝ
      (Set.range (fun i : Fin 2 ↦ (D.linear i : Form 1))) := by
    intro hell
    have hellZero := LinearMap.mem_ker.mp (hspanLe hell)
    rw [flatRhoOne_ell] at hellZero
    exact (NeZero.ne (1 : FlatOperatorAlgebra hflat)) hellZero
  rw [rankOneAdaptedLinearFamily]
  exact linearIndependent_fin_snoc.mpr
    ⟨D.linearIndependent_forms, hellNot⟩

/-- Hence the adapted family spans every linear form. -/
theorem rankOneAdaptedLinearFamily_span_eq_top
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 1)
    (D : RankOneLinearKernelBasis hflat) :
    Submodule.span ℝ (Set.range (rankOneAdaptedLinearFamily D)) = ⊤ := by
  apply (rankOneAdaptedLinearFamily_linearIndependent h2 D).span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_fin, finrank_form_one]

/-- The adapted family, packaged as an actual basis. -/
noncomputable def rankOneAdaptedLinearBasis
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 1)
    (D : RankOneLinearKernelBasis hflat) : Module.Basis (Fin 3) ℝ (Form 1) :=
  basisOfLinearIndependentOfCardEqFinrank
    (rankOneAdaptedLinearFamily_linearIndependent h2 D) (by
      rw [Fintype.card_fin, finrank_form_one])

@[simp] theorem rankOneAdaptedLinearBasis_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h2 : apolarHilbertValue lambda 2 4 = 1)
    (D : RankOneLinearKernelBasis hflat) (i : Fin 3) :
    rankOneAdaptedLinearBasis h2 D i = rankOneAdaptedLinearFamily D i := by
  exact congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank
      (rankOneAdaptedLinearFamily_linearIndependent h2 D)
      (by rw [Fintype.card_fin, finrank_form_one])) i

end TernarySextic
