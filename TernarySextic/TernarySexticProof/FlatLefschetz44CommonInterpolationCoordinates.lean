import TernarySextic.TernarySexticProof.FlatLefschetz44CommonInterpolationFiber
import TernarySextic.TernarySexticProof.ApolarHilbertBurch44CommonNormalized
import TernarySextic.TernarySexticProof.CommonFactor

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Coordinates of the five factor cubics in the common-factor
`(2,2,3)` apolar generator system. -/

/-- A simultaneous choice of the two linear quadratic-generator
coefficients and the scalar complementary-cubic coefficient for each of
the five factor cubics. -/
structure Flat44CommonFactorCoordinateData
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) where
  pairCoefficient : Fin 5 → Fin 2 → Form 1
  cubicCoefficient : Fin 5 → ℝ
  factorCoordinates : ∀ i : Fin 5,
    admissiblePointCubics u hu i =
      quadraticPairProductMap (degreeTwoApolarQuadrics44 lambda h2)
          (pairCoefficient i) +
        cubicCoefficient i • D.cubic

/-- First-order criticality places every factor cubic in the middle
apolar kernel, so the common-factor generator decomposition supplies
simultaneous coordinates for all five. -/
theorem exists_flat44CommonFactorCoordinateData
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4)
    (D : Flat44CommonGeneratorData (residualFunctional B p u) h2) :
    Nonempty (Flat44CommonFactorCoordinateData D u hu) := by
  have huKernel : ∀ i : Fin 5, admissiblePointCubics u hu i ∈
      leftApolarKernel (residualFunctional B p u) 3 3 := by
    intro i
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩)
  have hcoordinates : ∀ i : Fin 5,
      ∃ b : Fin 2 → Form 1, ∃ c : ℝ,
        admissiblePointCubics u hu i =
          quadraticPairProductMap
              (degreeTwoApolarQuadrics44
                (residualFunctional B p u) h2) b +
            c • D.cubic := by
    intro i
    have hi := huKernel i
    rw [D.cubicKernel_eq, Submodule.mem_sup] at hi
    obtain ⟨y, hy, z, hz, hyz⟩ := hi
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨b, c, ?_⟩
    calc
      admissiblePointCubics u hu i = y + z := hyz.symm
      _ = quadraticPairProductMap
              (degreeTwoApolarQuadrics44
                (residualFunctional B p u) h2) b +
            c • D.cubic := by rw [hb, hc]
  choose b c hbc using hcoordinates
  exact ⟨{
    pairCoefficient := b
    cubicCoefficient := c
    factorCoordinates := hbc }⟩

/-- If the complementary-cubic coefficient row vanished, all five factor
cubics would be divisible by the common quadratic factor.  Thus projective
gcd-freeness makes that scalar row nonzero. -/
theorem Flat44CommonFactorCoordinateData.cubicCoefficient_ne_zero
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {hu : IsAdmissiblePoint u}
    {h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4}
    {D : Flat44CommonGeneratorData (residualFunctional B p u) h2}
    (C : Flat44CommonFactorCoordinateData D u hu)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    C.cubicCoefficient ≠ 0 := by
  intro hc
  apply hgcdFree
  refine ⟨D.ell,
    fun i ↦ linearPairProductMap D.cofactor (C.pairCoefficient i), ?_, ?_⟩
  · intro hell
    apply D.ell_ne_zero
    exact Subtype.ext hell
  · intro i
    have hi := C.factorCoordinates i
    rw [congrFun hc i] at hi
    simp only [Pi.zero_apply, zero_smul, add_zero] at hi
    have hfactor : admissiblePointCubics u hu i =
        formMul D.ell
          (linearPairProductMap D.cofactor (C.pairCoefficient i)) := by
      rw [hi]
      apply Subtype.ext
      simp [quadraticPairProductMap, linearPairProductMap,
        D.quadratic_factor, formMul]
      ring
    exact congrArg Subtype.val hfactor

end TernarySextic
