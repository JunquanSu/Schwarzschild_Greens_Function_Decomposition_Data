import RWZ.QNMSharpRadialIncoming

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 1200000

theorem determinant_analytic {f g : ℂ→RadialState} {s : ℂ}
    (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s) :
    AnalyticAt ℂ (fun z=>horizonStateDet (f z) (g z)) s := by
  have f1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (f s)).comp_of_eq hf rfl
  have f2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (f s)).comp_of_eq hf rfl
  have g1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (g s)).comp_of_eq hg rfl
  have g2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (g s)).comp_of_eq hg rfl
  exact (f1.mul g2).sub (f2.mul g1)

/-- ACTUAL Down/UP normalization on the genuine plus-bank overlap.
The UP entry is the same finite-propagator collar family. -/
theorem actual_outgoing_pairing_overlap (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} {s : ℂ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hB : ExteriorCollar.farHeight<B) (hs : ‖s+(R:ℂ)‖≤a)
    (hd : 0≤(ExteriorJost.damping s 1).re) (X : ℝ) :
    horizonStateDet (PhysicalQNMExcitation.oppositeState ell s X)
      (QNMActualRadial.state ell a R B s X)= -2*s := by
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hre : s.re<0 := lt_of_le_of_lt (QNMActualRadial.disk_real_negative (by linarith) hs) (by linarith : -R/2<0)
  rw [PhysicalQNMExcitation.opposite_actual_bank ell hell hre hd,
    QNMActualRadial.actual_physical_plus_bank ell hell ha hR hB hs hd]
  simpa only [horizonStateDet,RWZ.wronskian,ContinuedUP.value,ContinuedUP.first,mul_comm] using
    ContinuedUP.global_basis_W .axial ell hell (σ:=1) (Or.inl rfl) hs0 hd X

/-- Exact ACTUAL W=-2s extends to the WHOLE fixed frequency disk.
The original bank is used only on its true open overlap. -/
theorem actual_outgoing_pairing (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hB : ExteriorCollar.farHeight<B) (X : ℝ) :
    EqOn (fun s=>horizonStateDet (PhysicalQNMExcitation.oppositeState ell s X)
      (QNMActualRadial.state ell a R B s X)) (fun s=> -2*s) (closedBall (-(R:ℂ)) a) := by
  have hRp : 0<R := by linarith
  have hu := QNMActualRadial.actual_state_analytic ell hell ha hR hB X
  have hf : AnalyticOnNhd ℂ (fun s=>horizonStateDet (PhysicalQNMExcitation.oppositeState ell s X)
      (QNMActualRadial.state ell a R B s X)) (closedBall (-(R:ℂ)) a) := by
    intro s hs
    have hn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
    have hre : s.re<0 := lt_of_le_of_lt (QNMActualRadial.disk_real_negative (by linarith) hn) (by linarith : -R/2<0)
    exact determinant_analytic (PhysicalQNMExcitation.opposite_state_analytic ell hell X hre) (hu s hs)
  have hg : AnalyticOnNhd ℂ (fun s : ℂ=> -2*s) (closedBall (-(R:ℂ)) a) := by intro s hs; fun_prop
  let z : ℂ := -(R:ℂ)-Complex.I*((a/2:ℝ):ℂ)
  have hz : z∈ball (-(R:ℂ)) a := by
    rw [mem_ball,dist_eq_norm]
    have he : z-(-(R:ℂ))= -Complex.I*((a/2:ℝ):ℂ) := by dsimp [z]; ring
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ha)]
    linarith
  have hzi : z.im<0 := by dsimp [z]; simp; linarith
  have he : (fun s=>horizonStateDet (PhysicalQNMExcitation.oppositeState ell s X)
      (QNMActualRadial.state ell a R B s X)) =ᶠ[𝓝 z] (fun s=> -2*s) := by
    have hb := isOpen_ball.mem_nhds hz
    have hi : ∀ᶠ s : ℂ in 𝓝 z,s.im<0 := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hzi
    filter_upwards [hb,hi] with s hs hsi
    have hn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using ball_subset_closedBall hs
    have hd : 0≤(ExteriorJost.damping s 1).re := by
      simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using (neg_pos.mpr hsi).le
    exact actual_outgoing_pairing_overlap ell hell ha hR hB hn hd X
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall _ _).isPreconnected (ball_subset_closedBall hz) he

/-- Shared-s normalization divides the raw W by s, never by a horizon factor. -/
theorem actual_outgoing_normalized_pairing (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} (ha : 0<a) (hR : 8*(a+1)≤R)
    (hB : ExteriorCollar.farHeight<B) {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) (X : ℝ) :
    horizonStateDet (PhysicalQNMExcitation.oppositeNormalized ell s X)
      (QNMActualRadial.normalizedState ell a R B s X)= -2 := by
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hw := actual_outgoing_pairing ell hell ha hR hB X hsb
  change horizonStateDet (PhysicalQNMExcitation.oppositeNormalized ell s X)
      (QNMActualRadial.normalizedState ell a R B s X)= -2
  have hd : horizonStateDet (PhysicalQNMExcitation.oppositeNormalized ell s X)
      (QNMActualRadial.normalizedState ell a R B s X)=
      horizonStateDet (PhysicalQNMExcitation.oppositeState ell s X) (QNMActualRadial.state ell a R B s X)/s := by
    dsimp [PhysicalQNMExcitation.oppositeNormalized,PhysicalQNMExcitation.oppositeState,QNMActualRadial.normalizedState,horizonStateDet]
    ring
  dsimp only at hw
  rw [hd,hw]; field_simp

end RWZ.QNMSharpRadial
