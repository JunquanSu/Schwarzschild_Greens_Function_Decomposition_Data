import RWZ.NegativeRadialChartsTail

namespace RWZ.NegativeRadialCharts
open Set Filter Metric Complex ExteriorJost
open scoped Topology

private theorem analytic_eq_of_vertical_tail {upper : Bool} {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (quadrant upper)) (hg : AnalyticOnNhd ℂ g (quadrant upper))
    {T : ℝ} (he : ∀t>T,f (exteriorRayPoint 1 0 (sign upper) t)=g (exteriorRayPoint 1 0 (sign upper) t)) :
    EqOn f g (quadrant upper) := by
  let t0 : ℝ := max T 0+1
  let Z0 : ℂ := exteriorRayPoint 1 0 (sign upper) t0
  have ht0 : 0<t0 := by dsimp [t0];linarith [le_max_right T 0]
  have htT : T<t0 := by dsimp [t0];linarith [le_max_left T 0]
  apply hf.eqOn_of_preconnected_of_mem_closure hg (quadrant_convex upper).isPreconnected
    (show Z0∈quadrant upper from ray_quadrant (by norm_num) ht0)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := t0+ε/2
  let Z : ℂ := exteriorRayPoint 1 0 (sign upper) t
  have ht : T<t := lt_trans htT (lt_add_of_pos_right t0 (half_pos hε))
  have hd : Z-Z0=speed (sign upper)*((ε/2:ℝ):ℂ) := by
    dsimp [Z,Z0,t]
    rw [ray_affine_identity,ray_affine_identity]
    push_cast
    ring
  have hn : ‖Z-Z0‖=ε/2 := by
    rw [hd,norm_mul,speed_norm (sign_cases upper),one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0<ε/2)]
  refine ⟨Z,⟨he t ht,?_⟩,?_⟩
  · simp only [mem_singleton_iff]
    intro hz
    rw [hz,sub_self,norm_zero] at hn
    linarith
  · calc
      dist Z0 Z=‖Z-Z0‖ := by rw [dist_eq_norm,norm_sub_rev]
      _=ε/2 := hn
      _<ε := by linarith

/-- Actual UP, with its ordinary spatial derivative, is the phase-restored
constructed radial chart on the WHOLE corresponding open RHP quadrant.
This is an exact actual spatial identification, not an asymptotic premise. -/
theorem actual_UP_quadrant_rows (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) :
    ∀X∈quadrant upper,
      spatialJost .axial ell (sign upper) (NegativeRadialBank.frequency N) X=
        pullbackValue (multipoleL ell) N upper X ∧
      deriv (spatialJost .axial ell (sign upper) (NegativeRadialBank.frequency N)) X=
        pullbackFirst (multipoleL ell) N upper X := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  have hu := (spatial_jost_holomorphic .axial ell hell (sign_cases upper)
    (NegativeRadialBank.frequency_nonzero hN) (NegativeRadialBank.frequency_damping N (sign upper))).mono
      (show quadrant upper⊆exteriorRightHalfPlane from fun _ hX=>hX.1)
  obtain ⟨T,hT⟩ := actual_bank_chart_tail ell hell hN upper (by norm_num : 0<(1:ℝ))
  have hv := analytic_eq_of_vertical_tail hu (pullback_value_analytic hL hN upper) (fun t ht=>(hT t ht).1)
  have hf := analytic_eq_of_vertical_tail hu.deriv (pullback_first_analytic hL hN upper) (fun t ht=>(hT t ht).2)
  exact fun X hX=>⟨hv hX,hf hX⟩

end RWZ.NegativeRadialCharts
