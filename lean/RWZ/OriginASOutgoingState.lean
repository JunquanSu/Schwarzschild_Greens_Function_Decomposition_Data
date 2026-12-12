import RWZ.OriginASOutgoingRadial

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_as_outgoing_radial_analytic (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) (h1 : ρ≠1) :
    AnalyticAt ℂ (originASOutgoingRadial ell) ρ :=
  (origin_as_outgoing_numerator_analytic ell h1).div analyticAt_id h0

theorem origin_as_outgoing_radial_derivative (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) (h1 : ρ≠1) :
    HasDerivAt (originASOutgoingRadial ell)
      ((deriv (originASOutgoingNumerator ell) ρ*ρ-originASOutgoingNumerator ell ρ)/ρ^2) ρ := by
  simpa only [one_mul,mul_one] using
    (origin_as_outgoing_numerator_analytic ell h1).differentiableAt.hasDerivAt.div
      (hasDerivAt_id ρ) h0

theorem origin_as_outgoing_xrow_analytic (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) (h1 : ρ≠1) :
    AnalyticAt ℂ (originASOutgoingXRow ell) ρ :=
  ((analyticAt_id.sub analyticAt_const).div analyticAt_id h0).mul
    (origin_as_outgoing_radial_analytic ell h0 h1).deriv

theorem origin_as_outgoing_origin_xrow (ell : ℕ) :
    Tendsto (fun ρ => ρ^3*originASOutgoingXRow ell ρ) (𝓝[≠] 0)
      (𝓝 (originASOutgoingNumerator ell 0)) := by
  have ha := origin_as_outgoing_numerator_analytic ell (ρ:=0) (by norm_num)
  have hc : ContinuousAt (fun ρ : ℂ =>
      (ρ-1)*(ρ*deriv (originASOutgoingNumerator ell) ρ-originASOutgoingNumerator ell ρ)) 0 :=
    (continuousAt_id.sub continuousAt_const).mul
      ((continuousAt_id.mul ha.deriv.continuousAt).sub ha.continuousAt)
  have ht : Tendsto (fun ρ : ℂ =>
      (ρ-1)*(ρ*deriv (originASOutgoingNumerator ell) ρ-originASOutgoingNumerator ell ρ))
      (𝓝[≠] 0) (𝓝 (originASOutgoingNumerator ell 0)) := by
    simpa only [zero_sub,zero_mul,neg_mul,one_mul,neg_neg] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_ne_nhds (by norm_num : (0:ℂ)≠1)).filter_mono nhdsWithin_le_nhds] with ρ h0 h1
  rw [originASOutgoingXRow,(origin_as_outgoing_radial_derivative ell h0 h1).deriv]
  field_simp [show ρ≠0 from h0]
  ring

/-- W is the physical ordinary D_X Wronskian. Both row limits are proved
independently; no differentiation of an asymptotic O-term is used. -/
theorem origin_as_outgoing_wronskian_limit (ell : ℕ) :
    Tendsto (fun ρ => wronskian
      (originRegularPhysical (multipoleL ell) (originASGamma (multipoleL ell)) ρ)
      (originRegularXState (multipoleL ell) (originASGamma (multipoleL ell)) ρ)
      (originASOutgoingRadial ell ρ) (originASOutgoingXRow ell ρ))
      (𝓝[≠] 0) (𝓝 (4*originASOutgoingNumerator ell 0)) := by
  have ht := ((origin_regular_value_unit (multipoleL ell) (originASGamma (multipoleL ell))).mul
    (origin_as_outgoing_origin_xrow ell)).sub
    ((origin_as_outgoing_origin_value ell).mul
      (origin_regular_x_row_unit (multipoleL ell) (originASGamma (multipoleL ell))))
  simp only [one_mul,mul_neg,mul_one] at ht
  have hh : originASOutgoingNumerator ell 0- -(originASOutgoingNumerator ell 0*3)=
      4*originASOutgoingNumerator ell 0 := by ring
  rw [hh] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ h0
  unfold wronskian
  field_simp [show ρ≠0 from h0]
  ring

end RWZ
