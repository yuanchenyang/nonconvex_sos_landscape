import TernarySextic.TernarySexticProof.FlatLefschetz
import TernarySextic.TernarySexticProof.SmallApolarGrowthMacaulay
import TernarySextic.TernarySexticProof.ApolarRankStratification

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Numerical flatness and a Lefschetz form in the rank-one middle branch. -/

/-- A zero degree-two apolar quotient forces the middle quotient to vanish:
the quadratic kernel is then all quadrics, and its linear multiples span all
cubics. -/
theorem apolarHilbertValue_three_three_eq_zero_of_two_four_eq_zero
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 0) :
    apolarHilbertValue lambda 3 3 = 0 := by
  have hK2dim : Module.finrank ℝ (leftApolarKernel lambda 2 4) =
      Module.finrank ℝ (Form 2) := by
    have hnullity :=
      (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 2 4 +
        Module.finrank ℝ (leftApolarKernel lambda 2 4) =
      Module.finrank ℝ (Form 2) at hnullity
    omega
  have hK2top : leftApolarKernel lambda 2 4 = ⊤ :=
    Submodule.eq_top_of_finrank_eq hK2dim
  have hK3top : leftApolarKernel lambda 3 3 = ⊤ := by
    apply top_unique
    rw [← submoduleProduct_top_eq_top 2 1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    apply formMul_mem_leftApolarKernel (x.1 : Form 2) (x.2 : Form 1)
    rw [hK2top]
    trivial
  have hmap : apolarPairingAt lambda 3 3 = 0 := by
    apply LinearMap.ker_eq_top.mp
    exact hK3top
  rw [apolarHilbertValue_eq_finrank_range, hmap]
  simp

/-- Middle rank one has the flat Hilbert pair `(1,1)`. -/
theorem apolar_flat_hilbert_pair_11_of_three_three_eq_one
    (lambda : ApolarFunctional)
    (h3 : apolarHilbertValue lambda 3 3 = 1) :
    apolarHilbertValue lambda 2 4 = 1 ∧
      apolarHilbertValue lambda 3 3 = 1 := by
  have h2le :=
    apolarHilbertValue_two_four_le_one_of_three_three_eq_one lambda h3
  have h2ne : apolarHilbertValue lambda 2 4 ≠ 0 := by
    intro h2
    have := apolarHilbertValue_three_three_eq_zero_of_two_four_eq_zero
      lambda h2
    omega
  constructor <;> omega

/-- If both middle pieces are one-dimensional, some linear form acts
nontrivially between them and hence is a flat Lefschetz form. -/
theorem exists_flatLefschetzForm_11
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 1)
    (h3 : apolarHilbertValue lambda 3 3 = 1) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  let K2 := leftApolarKernel lambda 2 4
  have hK2dim : Module.finrank ℝ K2 = 5 := by
    have hnullity :=
      (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 2 4 + Module.finrank ℝ K2 =
      Module.finrank ℝ (Form 2) at hnullity
    rw [h2, finrank_form_two] at hnullity
    omega
  have hK2ne : K2 ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, finrank_form_two] at hK2dim
    omega
  obtain ⟨q, _hqtop, hq⟩ :=
    SetLike.exists_of_lt ((lt_top_iff_ne_top).2 hK2ne)
  have hex : ∃ ell : Form 1,
      formMul q ell ∉ leftApolarKernel lambda 3 3 := by
    by_contra hnone
    push Not at hnone
    apply hq
    rw [mem_leftApolarKernel]
    intro g
    have hgprod : g ∈ submoduleProduct
        (⊤ : Submodule ℝ (Form 3)) (⊤ : Submodule ℝ (Form 1)) := by
      rw [submoduleProduct_top_eq_top]
      trivial
    induction hgprod using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨x, rfl⟩ := hg
        have hqell := hnone (x.2 : Form 1)
        rw [mem_leftApolarKernel] at hqell
        have hz := hqell (x.1 : Form 3)
        simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hz
    | zero => simp
    | add f g _hf _hg hfzero hgzero =>
        rw [Submodule.coe_add, mul_add, map_add, hfzero, hgzero, add_zero]
    | smul r f _hf hfzero =>
        calc
          lambda (q.1 * (r • f.1)) = lambda (r • (q.1 * f.1)) := by
            congr 1
            simp only [MvPolynomial.smul_eq_C_mul]
            ring
          _ = r • lambda (q.1 * f.1) := map_smul lambda r _
          _ = 0 := by rw [hfzero]; simp
  obtain ⟨ell, hell⟩ := hex
  have hcolonProper : flatApolarColon23 lambda ell ≠ ⊤ := by
    intro htop
    apply hell
    have hqColon : q ∈ flatApolarColon23 lambda ell := by
      rw [htop]
      trivial
    exact hqColon
  have hcolonDim : Module.finrank ℝ (flatApolarColon23 lambda ell) ≤ 5 := by
    have hlt : flatApolarColon23 lambda ell < ⊤ :=
      (lt_top_iff_ne_top).2 hcolonProper
    have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top, finrank_form_two] at hdimlt
    omega
  have hcolonDimEq :
      Module.finrank ℝ (flatApolarColon23 lambda ell) = 5 := by
    have hle := Submodule.finrank_mono
      (leftApolarKernel_two_le_flatApolarColon23 lambda ell)
    change Module.finrank ℝ K2 ≤
      Module.finrank ℝ (flatApolarColon23 lambda ell) at hle
    omega
  have hcolonEq : flatApolarColon23 lambda ell = K2 := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq
      (leftApolarKernel_two_le_flatApolarColon23 lambda ell)
      (by rw [hK2dim, hcolonDimEq])
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell ?_ ?_⟩
  · omega
  · simpa [K2] using hcolonEq

/-- A residual catalecticant of rank one therefore has a flat rank-one
operator algebra. -/
theorem exists_residual_flatLefschetzForm_of_rank_one
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 1) :
    ∃ ell : Form 1,
      IsFlatLefschetzForm (residualFunctional B p u) ell := by
  have h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 1 := by
    rw [residual_apolarHilbertValue_three_three_eq_catalecticantRank,
      hrank]
  obtain ⟨h2, h3'⟩ :=
    apolar_flat_hilbert_pair_11_of_three_three_eq_one
      (residualFunctional B p u) h3
  exact exists_flatLefschetzForm_11
    (residualFunctional B p u) h2 h3'

end TernarySextic
