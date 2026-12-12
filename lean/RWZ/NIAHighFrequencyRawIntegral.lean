import RWZ.NIAHighFrequencyBothLate
import RWZ.NIAHighFrequencyBothEarlier

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel MeasureTheory intervalIntegral
open scoped Topology ComplexConjugate

noncomputable def rawTimeDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν X Y T : ℝ) : ℂ :=
  (Real.exp (-ν*T):ℂ)*(niaGreenJump p ell hell ν X Y/(2*(Real.pi:ℂ)*Complex.I))

/-- The only discarded set here is the explicitly COUNTABLE normalization
lattice. This is a measure-theoretic integral bridge, never a pointwise
replacement of its actual physical Green germs by raw assigned values. -/
theorem horizon_nonresonant_ae : ∀ᵐ ν : ℝ ∂volume,HorizonNonresonant (-(ν:ℂ)) := by
  have hnot := (Set.countable_range (fun m : ℕ => (m:ℝ)/2)).ae_not_mem volume
  filter_upwards [hnot] with ν hν
  intro m hm he
  have hre := congrArg Complex.re he
  have hh : (m:ℝ)-2*ν=0 := by simpa [Complex.mul_re] using hre
  exact hν ⟨m,by linarith⟩

theorem actual_raw_density_ae (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ a0 : ℝ, 0<a0 ∧ ∀ a : ℝ, a0≤a → ∀ X Y T : ℝ,
      (fun ν => actualTimeDensity p ell hell ν X Y T)=ᵐ[volume.restrict (Ioi a)]
        (fun ν => rawTimeDensity p ell hell ν X Y T) := by
  obtain ⟨νa,C,hνa,hC,hb⟩ := actual_denominator p ell hell
  let a0 := max νa (PhysicalIncidenceProjector.threshold p ell 1)
  refine ⟨a0,hνa.trans_le (le_max_left _ _),?_⟩
  intro a ha X Y T
  filter_upwards [ae_restrict_of_ae horizon_nonresonant_ae,
    ae_restrict_mem measurableSet_Ioi] with ν hreg hν
  have hνa' : νa≤ν := ((le_max_left _ _).trans ha).trans hν.le
  have hνj : PhysicalIncidenceProjector.threshold p ell 1≤ν := ((le_max_right _ _).trans ha).trans hν.le
  have hνp : 0<ν := hνa.trans_le hνa'
  have he := (regular_density_ordinary p ell hell (by norm_num) hνj hνp
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1)) hreg (hb ν hνa').2.2 X Y).2
  rw [actualTimeDensity,rawTimeDensity,he]

/-- Strict late theorem for the literal existing RIGHT-minus-LEFT actual
full Green quotient. Raw values at countably many lattice points are
irrelevant to interval integrals; the actual lattice germs are proved in
actual_regular_density_physical, not erased by this AE bridge. -/
theorem raw_strict_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : spatialBudget X Y<T) :
    ∃ a : ℝ,0<a ∧ IntegrableOn (fun ν => rawTimeDensity p ell hell ν X Y T) (Ioi a) := by
  obtain ⟨a,ha,hi⟩ := actual_strict_integral p ell hell hX hY hT
  obtain ⟨b,hb,he⟩ := actual_raw_density_ae p ell hell
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  have hj : IntegrableOn (fun ν => actualTimeDensity p ell hell ν X Y T) (Ioi (max a b)) :=
    hi.mono_set (fun _ hν => (le_max_left a b).trans_lt hν)
  exact hj.congr (he _ (le_max_right _ _) X Y T)

theorem raw_earlier_not_improper (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : T<spatialBudget X Y) :
    ∃ a0 : ℝ,0<a0 ∧ ∀ a : ℝ,a0≤a →
      ¬ ∃ l : ℂ,Tendsto (fun B => ∫ ν in a..B,rawTimeDensity p ell hell ν X Y T) atTop (𝓝 l) := by
  obtain ⟨a0,ha0,hn⟩ := actual_earlier_not_improper p ell hell hX hY hT
  obtain ⟨b0,hb0,he⟩ := actual_raw_density_ae p ell hell
  refine ⟨max a0 b0,ha0.trans_le (le_max_left _ _),?_⟩
  intro a ha hl
  apply hn a ((le_max_left _ _).trans ha)
  obtain ⟨l,hl⟩ := hl
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with B hB
  have hEq := he a ((le_max_right _ _).trans ha) X Y T
  have hs : uIoc a B⊆Ioi a := by
    rw [uIoc_of_le hB]
    exact fun _ hν => hν.1
  exact (intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset hs hEq)).symm

end RWZ.NIAHighFrequency
