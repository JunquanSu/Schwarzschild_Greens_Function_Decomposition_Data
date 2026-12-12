import RWZ.QNMSharpRadialCompanion

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- Exact frame determinant; shared-s second rows give determinant -2. -/
theorem frame_pairing (s X : ℂ) (v w : RadialState) :
    horizonStateDet (horizonPeriodLeadingFrame s X v) (horizonPeriodLeadingFrame s X w)=
      -2*horizonStateDet v w := by
  rw [horizon_period_leading_frame_apply,horizon_period_leading_frame_apply]
  have he := horizon_period_leading_exp_cancel s X
  simp only [horizonStateDet,Prod.fst,Prod.snd]
  linear_combination (-2*(v.1*w.2-v.2*w.1))*he

theorem inverse_pairing (s X : ℂ) (v w : RadialState) :
    -2*horizonStateDet (horizonPeriodLeadingInverse s X v) (horizonPeriodLeadingInverse s X w)=
      horizonStateDet v w := by
  have hh := frame_pairing s X (horizonPeriodLeadingInverse s X v) (horizonPeriodLeadingInverse s X w)
  have h (v : RadialState) : horizonPeriodLeadingFrame s X (horizonPeriodLeadingInverse s X v)=v := by
    exact congrArg (fun f : RadialState →L[ℂ] RadialState => f v) (horizon_period_leading_inverse_right s X)
  simpa only [h v,h w] using hh.symm

/-- Unit-row reconstruction with the SAME scalar for both rows. -/
theorem division_reconstruct (e : ℂ) (he : e≠0) (v t : RadialState) :
    v-e • t=e • ((v.1/e,v.2/e)-t) := by
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd]
  <;> field_simp

/-- The exact incoming coefficient is stable under BOTH companion rows. -/
theorem incoming_coefficient_error {c d : RadialState} {f : ℂ} {E ε : ℝ}
    (hc : ‖c‖≤E) (hd : ‖d-((0,1):RadialState)‖≤ε) (hp : horizonStateDet c d=f) :
    ‖c.1-f‖≤2*E*ε := by
  have he : c.1-f=horizonStateDet c (((0,1):RadialState)-d) := by
    calc
      c.1-f=c.1-horizonStateDet c d := by rw [hp]
      _ = _ := by simp only [horizonStateDet,Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]; ring
  rw [he]
  calc
    _ ≤ 2*‖c‖*‖((0,1):RadialState)-d‖ := PhysicalIncidenceN1.det_bound _ _
    _ ≤ 2*E*ε := by
      rw [norm_sub_rev]
      have hE : 0≤E := (norm_nonneg _).trans hc
      gcongr

/-- Corresponding outgoing coefficient, with Down FIRST in W[Down,UP]. -/
theorem outgoing_coefficient_error {c d : RadialState} {E ε : ℝ}
    (hc : ‖c‖≤E) (hd : ‖d-((1,0):RadialState)‖≤ε) (hp : horizonStateDet d c=1) :
    ‖c.2-1‖≤2*E*ε := by
  have he : c.2-1=horizonStateDet (((1,0):RadialState)-d) c := by
    calc
      c.2-1=c.2-horizonStateDet d c := by rw [hp]
      _ = _ := by simp only [horizonStateDet,Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]; ring
  rw [he]
  calc
    _ ≤ 2*‖((1,0):RadialState)-d‖*‖c‖ := PhysicalIncidenceN1.det_bound _ _
    _ ≤ 2*E*ε := by
      rw [norm_sub_rev]
      have hE : 0≤E := (norm_nonneg _).trans hc
      calc
        _ = 2*‖c‖*‖d-((1,0):RadialState)‖ := by ring
        _ ≤ _ := by gcongr

/-- Positive-direction suppression retaining 1/R, not weakened to 1/sqrt R. -/
theorem forward_frame_error {a R X C H : ℝ} {s f : ℂ} {c : RadialState}
    (hR : 0<R) (hX : 0<X) (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hc : ‖c‖≤H) (he : ‖c.2-f‖≤C/R) :
    ‖Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)-(f,-f)‖≤(C+H/X)/R := by
  have hH : 0≤H := (norm_nonneg _).trans hc
  have hcross : ‖c.1*Complex.exp (2*s*(X:ℂ))‖≤(H/X)/R := by
    rw [norm_mul]
    exact (mul_le_mul ((norm_fst_le c).trans hc)
      (QNMActualRadial.disk_incoming_decay hR hX haR hs) (norm_nonneg _) hH).trans_eq (by ring)
  rw [QNMActualHorizon.positive_weighted_frame]
  have hid : (c.1*Complex.exp (2*s*(X:ℂ))+c.2,c.1*Complex.exp (2*s*(X:ℂ))-c.2)-(f,-f)=
      (c.1*Complex.exp (2*s*(X:ℂ))+(c.2-f),c.1*Complex.exp (2*s*(X:ℂ))-(c.2-f)) := by
    apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [hid,Prod.norm_def]
  apply max_le
  · exact (norm_add_le _ _).trans ((add_le_add hcross he).trans_eq (by ring))
  · exact (norm_sub_le _ _).trans ((add_le_add hcross he).trans_eq (by ring))

end RWZ.QNMSharpRadial
