import RWZ.QNMActualRadialEnergy

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric ExteriorJost
open scoped Topology

/-- Reanchor the ORIGINAL whole-real UP state by the SAME finite physical
propagator. This is ordinary IVP reproduction, not endpoint uniqueness. -/
theorem continued_up_reanchor (ell : ℕ) (hell : 2≤ell) (sigma : ℝ) (s : ℂ) (A X : ℝ) :
    physicalRadialPropagator (physicalPotential .axial ell) s A X
      (ContinuedUP.state .axial ell sigma s A)=ContinuedUP.state .axial ell sigma s X := by
  have he := physical_radial_propagator_reproduces (physical_potential_properties .axial ell hell).1 s A
    (fun t => (ContinuedUP.value_hasDerivAt .axial ell hell sigma s t).differentiableAt.hasDerivAt)
    (ContinuedUP.value_ode .axial ell hell sigma s) X
  rw [ContinuedUP.value_derivative .axial ell hell sigma s] at he
  simpa only [ContinuedUP.value,ContinuedUP.first,Prod.mk.eta] using he

/-- Physical plus-bank identity retains the closed damping guard. The
analytic disk family is not relabeled as that bank across the cut. -/
theorem actual_physical_plus_bank (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} {s : ℂ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hB : ExteriorCollar.farHeight<B) (hs : ‖s+(R:ℂ)‖≤a)
    (hd : 0≤(damping s 1).re) (X : ℝ) :
    state ell a R B s X=ContinuedUP.state .axial ell 1 s X := by
  have hRp : 0<R := by linarith
  have hh : 0<1/R := one_div_pos.mpr hRp
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hc := ExteriorCollar.collar_family_physical_bank .axial ell hell ha hR hB (Or.inl rfl)
    (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs) hd
  have hi := ContinuedUP.state_eq_spatial .axial ell hell (Or.inl rfl) hs0 hd hh
  have hx : exteriorRayPoint (1/R) 0 1 0=(((1/R:ℝ):ℂ)) := by simp [exteriorRayPoint]
  have hu := spatial_jost_ray .axial ell (1/R) 1 0 s
  have hv := (spatial_jost_derivative_ray .axial ell hell hh (Or.inl rfl) hs0 hd 0).deriv
  rw [hx] at hu hv
  change ContinuedUP.state .axial ell 1 s (1/R)=
    (spatialJost .axial ell 1 s (((1/R:ℝ):ℂ)),deriv (spatialJost .axial ell 1 s) (((1/R:ℝ):ℂ))) at hi
  rw [hu,hv] at hi
  have hseed : seed ell a R B s=ContinuedUP.state .axial ell 1 s (1/R) := by
    rw [hi]
    simp only [seed,hc]
    apply Prod.ext
    · rfl
    · dsimp only
      field_simp <;> ring
  unfold state
  rw [hseed]
  exact continued_up_reanchor ell hell 1 s (1/R) X

theorem actual_weighted_analytic (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} (ha : 0<a) (hR : 8*(a+1)≤R) (hB : ExteriorCollar.farHeight<B) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => weightedState ell a R B s X) (closedBall (-(R:ℂ)) a) := by
  have hc := actual_state_analytic ell hell ha hR hB X
  intro s hs
  have hn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hn).2.1
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (state ell a R B s X)).comp_of_eq (hc s hs) rfl
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (state ell a R B s X)).comp_of_eq (hc s hs) rfl
  have he : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(X:ℂ))) s := by fun_prop
  exact he.smul (h1.prod (h2.div analyticAt_id hs0))

theorem actual_weighted_physical_plus_bank (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} {s : ℂ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hB : ExteriorCollar.farHeight<B) (hs : ‖s+(R:ℂ)‖≤a)
    (hd : 0≤(damping s 1).re) (X : ℝ) :
    weightedState ell a R B s X=Complex.exp (s*(X:ℂ)) •
      (ContinuedUP.value .axial ell 1 s X,ContinuedUP.first .axial ell 1 s X/s) := by
  simp only [weightedState,normalizedState,actual_physical_plus_bank ell hell ha hR hB hs hd,
    ContinuedUP.value,ContinuedUP.first]

end RWZ.QNMActualRadial
