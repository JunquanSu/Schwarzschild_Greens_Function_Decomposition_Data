import RWZ.PhysicalIncidenceProjectorMonodromy

namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def threshold (p : Parity) (ell : ℕ) (a : ℝ) : ℝ :=
  8*(a+1)+8*potentialMass (physicalPotential p ell)+1

noncomputable def companion (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (h : ℝ) (s : ℂ) : RadialState := horizonFloquetCanonicalState p ell hell s (-s) (-h)

theorem disk_domain (p : Parity) (ell : ℕ) {a R : ℝ} (ha : 0 < a)
    (hR : threshold p ell a ≤ R) {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) :
    0 < R ∧ 8*(a+1) ≤ R ∧ s.re < 0 ∧ s ≠ 0 ∧
      8*potentialMass (physicalPotential p ell) ≤ ‖s‖ := by
  have hQ : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg fun x => abs_nonneg _
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hre : s.re+R ≤ a := by
    have hh := (Complex.re_le_norm (s+(R:ℂ))).trans hn
    simpa using hh
  have hn' : -s.re ≤ ‖s‖ := by linarith [(abs_le.mp (Complex.abs_re_le_norm s)).1]
  have hRp : 0 < R := by dsimp [threshold] at hR; linarith
  have hsneg : s.re < 0 := by dsimp [threshold] at hR; linarith
  refine ⟨hRp,by dsimp [threshold] at hR; linarith,hsneg,?_,?_⟩
  · intro he; simp [he] at hsneg
  · dsimp [threshold] at hR
    linarith

/-- The canonical UHP rows equal the SAME actual Volterra IN rows on an
open neighborhood. Analyticity is inherited from the constructed series. -/
theorem canonical_uhp_state_analytic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (X : ℝ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t => (canonicalHorizon d t X,deriv (canonicalHorizon d t) X)) s := by
  have he : (fun t => (complexHorizonIN d.V t X,deriv (complexHorizonIN d.V t) X)) =ᶠ[𝓝 s]
      (fun t => (canonicalHorizon d t X,deriv (canonicalHorizon d t) X)) := by
    filter_upwards [complex_horizon_halfplane_open.mem_nhds hs] with t ht
    rw [upper_kernel_canonical_eq d hVi t ht]
  exact (Volt.Hol.full_state_analytic hVi d.continuous X s hs).congr he

theorem companion_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (h : ℝ) {s : ℂ} (hs : s.re < 0) : AnalyticAt ℂ (companion p ell hell h) s := by
  have hm : 0 < (-s).re := by simpa using neg_pos.mpr hs
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hc := (canonical_uhp_state_analytic (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) (-h) hm).comp
    (f:=fun t : ℂ => -t) analyticAt_id.neg
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (canonicalHorizon (horizonArcExpansion p ell hell) (-s) (-h),
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-s)) (-h))).comp
    (f:=fun t : ℂ => (canonicalHorizon (horizonArcExpansion p ell hell) (-t) (-h),
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-t)) (-h))) hc
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (canonicalHorizon (horizonArcExpansion p ell hell) (-s) (-h),
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-s)) (-h))).comp
    (f:=fun t : ℂ => (canonicalHorizon (horizonArcExpansion p ell hell) (-t) (-h),
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-t)) (-h))) hc
  exact h1.prod (h2.div analyticAt_id hs0)

/-- BOTH genuine UHP unit errors at the fixed negative anchor. The second
row is normalized by shared s, hence its free value is MINUS one. -/
theorem companion_unit_errors (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) :
    ‖(companion p ell hell (1/R) s).1/Complex.exp (s*((1/R:ℝ):ℂ))-1‖ ≤ (1/2:ℝ) ∧
    ‖(companion p ell hell (1/R) s).2/Complex.exp (s*((1/R:ℝ):ℂ))+1‖ ≤ (1/2:ℝ) := by
  have hd := disk_domain p ell ha hR hs
  have hm : 0 < (-s).re := by simpa using neg_pos.mpr hd.2.2.1
  have hQ0 : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg fun x => abs_nonneg _
  have h4 : 4*potentialMass (horizonArcExpansion p ell hell).V ≤ ‖-s‖ := by
    rw [horizon_state_bounds_expansion_potential,norm_neg]
    linarith [hd.2.2.2.2]
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hd.2.2.2.1
  have hv := horizon_left_in_envelope_error (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) hm h4 (-1/R)
  rw [←horizon_hatted_unit_value_eq] at hv
  have hp := horizon_hatted_unit_derivative_error (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) hm h4 (-1/R)
  have hx : ((-1/R:ℝ):ℂ) = -((1/R:ℝ):ℂ) := by push_cast; ring
  have hex : (-s)*((-1/R:ℝ):ℂ) = s*((1/R:ℝ):ℂ) := by rw [hx]; ring
  rw [hex,norm_neg,horizon_state_bounds_expansion_potential] at hv hp
  have h2 : 2*potentialMass (physicalPotential p ell)/‖s‖ ≤ (1/2:ℝ) :=
    (div_le_iff₀ hn).mpr (by linarith [hd.2.2.2.2])
  have h4' : 4*potentialMass (physicalPotential p ell)/‖s‖ ≤ (1/2:ℝ) :=
    (div_le_iff₀ hn).mpr (by linarith [hd.2.2.2.2])
  constructor
  · simpa only [companion,horizonFloquetCanonicalState,neg_div] using hv.trans h2
  · have he : (companion p ell hell (1/R) s).2/Complex.exp (s*((1/R:ℝ):ℂ))+1 =
        -(deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-s)) (-1/R)/
          ((-s)*Complex.exp (s*((1/R:ℝ):ℂ)))-1) := by
      dsimp [companion,horizonFloquetCanonicalState]
      rw [show -(1/R:ℝ) = -1/R by ring]
      field_simp [hd.2.2.2.1,Complex.exp_ne_zero]
      ring
    rw [he,norm_neg]
    exact hp.trans h4'

/-- Component nonvanishing comes from the actual SECOND unit row, not
from a lower bound for the product norm of the companion. -/
theorem companion_second_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R)
    {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) :
    (companion p ell hell (1/R) s).2 ≠ 0 := by
  intro he
  have hh := (companion_unit_errors p ell hell ha hR hs).2
  rw [he,zero_div,zero_add,norm_one] at hh
  norm_num at hh

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.companion_unit_errors
#print axioms RWZ.PhysicalIncidenceProjector.companion_second_nonzero
