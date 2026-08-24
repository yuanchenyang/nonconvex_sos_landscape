import TernarySextic.TernarySexticProof.EssentialFlat33LocalAlgebraCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! # Concrete coordinates in the curvilinear length-three case

These lemmas record only consequences of an already supplied curvilinear
basis `t,t^2`.  In particular, no rank condition on augmented residue
columns is used to infer that the local algebra is curvilinear (or fat).
-/

/-- In a three-dimensional finite real algebra, every nilpotent element has
cube zero.  This is the finite-dimensional nilpotence bound, proved using
stabilization of kernels of powers of the multiplication endomorphism. -/
theorem cube_eq_zero_of_isNilpotent_of_finrank_eq_three
    {R : Type*} [CommRing R] [Algebra ℝ R]
    [FiniteDimensional ℝ R]
    (hfin : Module.finrank ℝ R = 3)
    {x : R} (hx : IsNilpotent x) :
    x ^ 3 = 0 := by
  let f : Module.End ℝ R := LinearMap.mulLeft ℝ x
  have hf : IsNilpotent f :=
    (LinearMap.isNilpotent_mulLeft_iff ℝ x).mpr hx
  obtain ⟨n, hn⟩ := hf
  have hkerN : LinearMap.ker (f ^ n) = ⊤ := by
    rw [hn, LinearMap.ker_zero]
  have hle := Module.End.ker_pow_le_ker_pow_finrank f n
  have hkerFin : LinearMap.ker (f ^ Module.finrank ℝ R) = ⊤ := by
    apply top_unique
    rw [← hkerN]
    exact hle
  have hfFin : f ^ Module.finrank ℝ R = 0 :=
    LinearMap.ker_eq_top.mp hkerFin
  rw [hfin, LinearMap.pow_mulLeft] at hfFin
  exact (LinearMap.mulLeft_eq_zero_iff ℝ R (x ^ 3)).mp hfFin

/-- Cubic polarization: if every element of a real linear subspace has
cube zero, then every triple product of elements of that subspace is zero.
No finite-dimensional hypothesis is needed. -/
theorem triple_mul_eq_zero_of_forall_mem_cube_eq_zero
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : Submodule ℝ R)
    (hcube : ∀ x ∈ W, x ^ 3 = 0)
    {x y z : R} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    (x * y) * z = 0 := by
  have hxyz : (x + y + z) ^ 3 = 0 :=
    hcube (x + y + z) (W.add_mem (W.add_mem hx hy) hz)
  have hxy : (x + y) ^ 3 = 0 :=
    hcube (x + y) (W.add_mem hx hy)
  have hxz : (x + z) ^ 3 = 0 :=
    hcube (x + z) (W.add_mem hx hz)
  have hyz : (y + z) ^ 3 = 0 :=
    hcube (y + z) (W.add_mem hy hz)
  have hx3 : x ^ 3 = 0 := hcube x hx
  have hy3 : y ^ 3 = 0 := hcube y hy
  have hz3 : z ^ 3 = 0 := hcube z hz
  have hsix : (6 : ℝ) • ((x * y) * z) = 0 := by
    rw [Algebra.smul_def]
    calc
      algebraMap ℝ R 6 * ((x * y) * z) =
          (x + y + z) ^ 3 - (x + y) ^ 3 - (x + z) ^ 3 -
            (y + z) ^ 3 + x ^ 3 + y ^ 3 + z ^ 3 := by
        rw [map_ofNat]
        ring
      _ = 0 := by rw [hxyz, hxy, hxz, hyz, hx3, hy3, hz3]; ring
  exact (smul_eq_zero.mp hsix).resolve_left (by norm_num)

/-- Every element of a two-dimensional ideal with basis `t,t^2` has the
expected two-term coordinate expansion. -/
theorem exists_smul_add_smul_square_eq_of_curvilinear_basis
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : Submodule ℝ R) (t : R)
    (b : Module.Basis (Fin 2) ℝ W)
    (hb0 : (b 0 : R) = t) (hb1 : (b 1 : R) = t ^ 2)
    (x : R) (hx : x ∈ W) :
    ∃ a c : ℝ, x = a • t + c • (t ^ 2) := by
  let xW : W := ⟨x, hx⟩
  refine ⟨b.repr xW 0, b.repr xW 1, ?_⟩
  have hrepr' : xW =
      (b.repr xW 0) • b 0 + (b.repr xW 1) • b 1 := by
    calc
      xW = ∑ i, (b.repr xW i) • b i := (b.sum_repr xW).symm
      _ = (b.repr xW 0) • b 0 + (b.repr xW 1) • b 1 := by
        rw [Fin.sum_univ_two]
  have hval := congrArg Subtype.val hrepr'
  change x =
    (b.repr xW 0) • (b 0 : R) + (b.repr xW 1) • (b 1 : R) at hval
  simpa only [hb0, hb1] using hval

/-- If `t^2` annihilates the whole coordinate plane, products of two
elements of that plane lie on the line spanned by `t^2`. -/
theorem exists_smul_square_eq_mul_of_curvilinear_submodule_basis
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : Submodule ℝ R) (t : R) (ht : t ∈ W)
    (htSocle : ∀ z ∈ W, (t ^ 2) * z = 0)
    (b : Module.Basis (Fin 2) ℝ W)
    (hb0 : (b 0 : R) = t) (hb1 : (b 1 : R) = t ^ 2)
    (x y : R) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ a : ℝ, x * y = a • (t ^ 2) := by
  obtain ⟨a, c, rfl⟩ :=
    exists_smul_add_smul_square_eq_of_curvilinear_basis
      W t b hb0 hb1 x hx
  obtain ⟨d, e, rfl⟩ :=
    exists_smul_add_smul_square_eq_of_curvilinear_basis
      W t b hb0 hb1 y hy
  have htCube : (t ^ 2) * t = 0 := htSocle t ht
  have htSqMem : t ^ 2 ∈ W := by
    have hb1Mem : (b 1 : R) ∈ W := (b 1).2
    simpa only [hb1] using hb1Mem
  have htFourth : (t ^ 2) * (t ^ 2) = 0 :=
    htSocle (t ^ 2) htSqMem
  have htCube' : t * (t ^ 2) = 0 := by
    rw [mul_comm]
    exact htCube
  refine ⟨a * d, ?_⟩
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, htCube, htCube', htFourth, smul_zero, add_zero]
  rw [pow_two, mul_comm]

/-- Cube-zero makes every product in a curvilinear ideal a real multiple
of the single socle generator `t^2`. -/
theorem exists_smul_square_eq_mul_of_curvilinear_basis
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (I : Ideal R)
    (hcube : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, (x * y) * z = 0)
    (t : R) (ht : t ∈ I)
    (b : Module.Basis (Fin 2) ℝ I)
    (hb0 : (b 0 : R) = t) (hb1 : (b 1 : R) = t ^ 2)
    (x y : R) (hx : x ∈ I) (hy : y ∈ I) :
    ∃ a : ℝ, x * y = a • (t ^ 2) := by
  obtain ⟨a, c, rfl⟩ :=
    exists_smul_add_smul_square_eq_of_curvilinear_basis
      (I.restrictScalars ℝ) t b hb0 hb1 x hx
  obtain ⟨d, e, rfl⟩ :=
    exists_smul_add_smul_square_eq_of_curvilinear_basis
      (I.restrictScalars ℝ) t b hb0 hb1 y hy
  have htCube : (t ^ 2) * t = 0 := by
    simpa [pow_two] using hcube t ht t ht t ht
  have htFourth : (t ^ 2) * (t ^ 2) = 0 := by
    have htSqI : t ^ 2 ∈ I := by
      simpa [pow_two] using I.mul_mem_left t ht
    simpa [pow_two] using hcube t ht t ht (t ^ 2) htSqI
  have htCube' : t * (t ^ 2) = 0 := by
    rw [mul_comm]
    exact htCube
  refine ⟨a * d, ?_⟩
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, htCube, htCube', htFourth, smul_zero, add_zero]
  rw [pow_two, mul_comm]

/-- The basis output of the intrinsic flat-algebra dichotomy gives a
one-dimensional product space in the curvilinear branch. -/
theorem essentialFlat33_realMaximalIdeal_squareZero_or_curvilinearProductLine
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hcube : ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
      ∀ z ∈ m.asIdeal, (x * y) * z = 0) :
    (∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal, x * y = 0) ∨
      ∃ (t : FlatOperatorAlgebra hflat) (_ht : t ∈ m.asIdeal),
        t ^ 2 ≠ 0 ∧
        (∀ z ∈ m.asIdeal, (t ^ 2) * z = 0) ∧
        ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
          ∃ a : ℝ, x * y = a • (t ^ 2) := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  obtain hzero | ⟨t, ht, htSq, htSocle, b, hb0, hb1⟩ :=
    essentialFlat33_realMaximalIdeal_squareZero_or_curvilinear
      hflat h2 m hreal hcube
  · exact Or.inl hzero
  · refine Or.inr ⟨t, ht, htSq, htSocle, ?_⟩
    intro x hx y hy
    exact
      @exists_smul_square_eq_mul_of_curvilinear_submodule_basis
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat)
        (maximalIdealRealSubmodule m) t ht htSocle b hb0 hb1 x y hx hy

/-- Elementwise cube-zero on the real maximal-ideal subspace is a sufficient
local nilpotence premise for the fat/curvilinear product-line dichotomy. -/
theorem essentialFlat33_realMaximalIdeal_squareZero_or_curvilinearProductLine_of_cubeZero
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hcube : ∀ x ∈ m.asIdeal, x ^ 3 = 0) :
    (∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal, x * y = 0) ∨
      ∃ (t : FlatOperatorAlgebra hflat) (_ht : t ∈ m.asIdeal),
        t ^ 2 ≠ 0 ∧
        (∀ z ∈ m.asIdeal, (t ^ 2) * z = 0) ∧
        ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
          ∃ a : ℝ, x * y = a • (t ^ 2) := by
  apply essentialFlat33_realMaximalIdeal_squareZero_or_curvilinearProductLine
    hflat h2 m hreal
  intro x hx y hy z hz
  exact
    @triple_mul_eq_zero_of_forall_mem_cube_eq_zero
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (maximalIdealRealSubmodule m) hcube x y z hx hy hz

/-- If the chosen maximal ideal is contained in the nilradical—equivalently,
the three-dimensional algebra is genuinely local at this component—then the
finite-dimensional nilpotence bound discharges the elementwise cube-zero
premise.  This hypothesis deliberately excludes mixed components, whose
maximal ideals contain complementary idempotents. -/
theorem essentialFlat33_realMaximalIdeal_squareZero_or_curvilinearProductLine_of_le_nilradical
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hnil : m.asIdeal ≤ nilradical (FlatOperatorAlgebra hflat)) :
    (∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal, x * y = 0) ∨
      ∃ (t : FlatOperatorAlgebra hflat) (_ht : t ∈ m.asIdeal),
        t ^ 2 ≠ 0 ∧
        (∀ z ∈ m.asIdeal, (t ^ 2) * z = 0) ∧
        ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
          ∃ a : ℝ, x * y = a • (t ^ 2) := by
  apply
    essentialFlat33_realMaximalIdeal_squareZero_or_curvilinearProductLine_of_cubeZero
      hflat h2 m hreal
  intro x hx
  have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  apply @cube_eq_zero_of_isNilpotent_of_finrank_eq_three
    (FlatOperatorAlgebra hflat)
    (instCommRingFlatOperatorAlgebra hflat)
    (instAlgebraFlatOperatorAlgebra hflat)
    (instModuleFiniteFlatOperatorAlgebra hflat) htotal x
  exact mem_nilradical.mp (hnil hx)

/-- In the curvilinear branch, `t^2` is exactly the nonzero square-zero
socle class needed by the existing one-honest-class endpoint.  Thus the
only remaining graded input is membership of the displayed localized
factor vector in `flatCubicSyzygyClassSpace`. -/
theorem essentialFlat33_curvilinear_good_of_one_honest_class
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (t : FlatOperatorAlgebra hflat)
    (ht : t ∈ m.asIdeal)
    (htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzClass : essentialFlat33AugmentedFactorPart
        (fun j ↦ (t ^ 2) * z.1 j) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m (t ^ 2) ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  have htSqMem : t ^ 2 ∈ m.asIdeal := by
    simpa only [pow_two] using m.asIdeal.mul_mem_left t ht
  have htSqSocle : t ^ 2 ∈ m.asIdeal.annihilator := by
    exact Submodule.mem_annihilator.mpr htSocle
  have htSqSquare : (t ^ 2) ^ 2 = 0 :=
    htSocle (t ^ 2) htSqMem
  apply essentialFlat33_squareZero_good_of_one_honest_class
    hu L hflat h2 a s m (t ^ 2) htSq htSqSocle htSqSquare
      z hzVisible
  simpa only [Pi.smul_apply, smul_eq_mul] using hzClass

/-!
This is the intrinsic local-algebra normalization available at present.  The
last theorem isolates the genuinely graded remainder: the rank-one residue
coordinates of the five factor columns and the two Hilbert--Burch columns
must produce a nonzero augmented relation whose `t^2`-localized factor part
lies in `flatCubicSyzygyClassSpace`.  The product-line identity controls its
local multiplication, but does not by itself supply that global cubic lift.
-/

end TernarySextic
