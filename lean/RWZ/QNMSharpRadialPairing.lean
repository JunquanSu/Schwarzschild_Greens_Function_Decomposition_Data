import RWZ.QNMParityTransfer

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- Trace-zero actual ordered-series flow preserves the state determinant.
The propagator is NOT defined from an eigenbasis or a desired W value. -/
theorem propagation_pairing (k : ℂ) {w : ℝ→ℂ} (hw : Continuous w)
    (v u : RadialState) (T : ℝ) :
    horizonStateDet (propagationSeries (horizonMonodromyGenerator k w) T v)
      (propagationSeries (horizonMonodromyGenerator k w) T u)=horizonStateDet v u := by
  let F := fun t=>propagationSeries (horizonMonodromyGenerator k w) t v
  let G := fun t=>propagationSeries (horizonMonodromyGenerator k w) t u
  have hF (t : ℝ) : HasDerivAt F (k*(F t).2,k*(F t).1+w t*(F t).1) t := by
    simpa only [horizon_monodromy_generator_apply] using
      propagation_action_derivative (horizon_monodromy_generator_continuous k hw) v t
  have hG (t : ℝ) : HasDerivAt G (k*(G t).2,k*(G t).1+w t*(G t).1) t := by
    simpa only [horizon_monodromy_generator_apply] using
      propagation_action_derivative (horizon_monodromy_generator_continuous k hw) u t
  have hd (t : ℝ) : HasDerivAt (fun x=>horizonStateDet (F x) (G x)) 0 t := by
    have hf1 : HasDerivAt (fun x=>(F x).1) (k*(F t).2) t := (hF t).fst
    have hf2 : HasDerivAt (fun x=>(F x).2) (k*(F t).1+w t*(F t).1) t := (hF t).snd
    have hg1 : HasDerivAt (fun x=>(G x).1) (k*(G t).2) t := (hG t).fst
    have hg2 : HasDerivAt (fun x=>(G x).2) (k*(G t).1+w t*(G t).1) t := (hG t).snd
    convert ((hf1.mul hg2).sub (hf2.mul hg1)) using 1
    dsimp [horizonStateDet]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 0 T
  simpa only [F,G,propagation_series_initial,ContinuousLinearMap.id_apply] using hc.symm

theorem actual_period_pairing (p : Parity) (ell : ℕ) (hell : 2≤ell) (h : ℝ) (hh : 0<h)
    (s : ℂ) (v u : RadialState) :
    horizonStateDet (horizonMonodromyOperator p ell h s v) (horizonMonodromyOperator p ell h s u)=
      horizonStateDet v u :=
  propagation_pairing (Complex.I*s) (horizon_monodromy_perturbation_continuous p ell hell h hh s) v u (2*Real.pi)

theorem multiplier_product (s : ℂ) : horizonFloquetMultiplier s*horizonFloquetMultiplier (-s)=1 := by
  unfold horizonFloquetMultiplier
  rw [←Complex.exp_add]
  have he : 2*(Real.pi:ℂ)*Complex.I*s+2*(Real.pi:ℂ)*Complex.I*(-s)=0 := by ring
  rw [he,Complex.exp_zero]

/-- Elementary exact projector pairing. Primitive determinant/eigenstate
premises are discharged below by the ACTUAL period and UHP companion. -/
theorem regularized_pairing (P : RadialState →L[ℂ] RadialState) (V : RadialState) (mu nu : ℂ)
    (hmu : mu≠0) (hV : V.2≠0) (hprod : mu*nu=1)
    (hpres : horizonStateDet (P (1,0)) (P V)=horizonStateDet (1,0) V)
    (heig : P V=nu • V) :
    horizonStateDet ((-2/(mu*V.2)) • (P (1,0)-nu • ((1,0):RadialState))) V=-2*(1-nu/mu) := by
  rw [heig] at hpres
  have he : horizonStateDet (P (1,0)) V=mu*V.2 := by
    have hx : nu*horizonStateDet (P (1,0)) V=V.2 := by
      simp only [horizonStateDet,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd,one_mul,zero_mul,sub_zero] at hpres ⊢
      linear_combination hpres
    linear_combination mu*hx-(horizonStateDet (P (1,0)) V)*hprod
  have hi : horizonStateDet ((-2/(mu*V.2)) • (P (1,0)-nu • ((1,0):RadialState))) V=
      (-2/(mu*V.2))*(horizonStateDet (P (1,0)) V-nu*V.2) := by
    simp only [horizonStateDet,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd,smul_eq_mul]
    ring
  rw [hi,he]
  field_simp [hmu,hV]
  ring

/-- Actual hatted H / genuine UHP H(-s) pairing at the actual anchor,
ALL whole-disk frequencies INCLUDING lattice, no nonresonance on s. -/
theorem actual_horizon_pairing (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) :
    horizonStateDet (PhysicalIncidenceProjector.hatAt p ell hell R s)
      (PhysicalIncidenceProjector.companion p ell hell (1/R) s)=-2*PhysicalIncidenceProjector.factor s := by
  have hd := PhysicalIncidenceProjector.disk_domain p ell ha hR hs
  have hh : 0<1/R := one_div_pos.mpr hd.1
  have hm := (positive_parameter_nonresonant (-s) (by simpa using neg_pos.mpr hd.2.2.1)).2
  have hv := horizon_floquet_eigenstate_minus p ell hell s hd.2.2.2.1 hm (1/R) hh
  have he := regularized_pairing (horizonMonodromyOperator p ell (1/R) s)
    (PhysicalIncidenceProjector.companion p ell hell (1/R) s)
    (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s))
    (PhysicalIncidenceProjector.multiplier_nonzero s)
    (PhysicalIncidenceProjector.companion_second_nonzero p ell hell ha hR hs) (multiplier_product s)
    (actual_period_pairing p ell hell (1/R) hh s _ _) hv
  simpa only [PhysicalIncidenceProjector.hatAt,PhysicalIncidenceProjector.factor_ratio] using he

end RWZ.QNMSharpRadial
