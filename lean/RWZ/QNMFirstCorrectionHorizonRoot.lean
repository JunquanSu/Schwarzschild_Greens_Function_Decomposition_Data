import RWZ.PhysicalBesselPotentialInverse
import RWZ.HorizonCriticalCollarLocal
import RWZ.BesselBoundsComplexError

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def uniformizerFactor (ρ : ℂ) : ℂ :=
  Complex.exp (Complex.log (2*physicalOriginFactor ρ)/2)

theorem uniformizer_factor_zero : uniformizerFactor 0=1 := by
  simp [uniformizerFactor,physical_origin_factor_zero]

theorem uniformizer_factor_continuous : ContinuousAt uniformizerFactor 0 := by
  have hs : 2*physicalOriginFactor 0∈Complex.slitPlane := by
    norm_num [physical_origin_factor_zero,Complex.slitPlane]
  exact (((continuousAt_const.mul physical_origin_factor_analytic_zero.continuousAt).clog hs).div_const 2).cexp

/-- The square lies in the right halfplane and the uniformizer is close
to the ACTUAL rho with Re rho>0. This excludes the other square-root sign. -/
theorem uniformizer_right_cone {ρ w : ℂ} (hr : 0<ρ.re) (hw : 0<(w^2).re)
    (he : ‖w-ρ‖≤‖ρ‖/4) : 0<w.re := by
  by_contra hn
  have hwr : w.re≤0 := le_of_not_gt hn
  have hsq : 0<w.re^2-w.im^2 := by simpa only [pow_two,Complex.mul_re] using hw
  have hnorm : ‖w‖^2=w.re^2+w.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hcone : ‖w‖≤ -2*w.re := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith only [hwr])).mp
    nlinarith only [hnorm,hsq,sq_nonneg w.re]
  have herr := (Complex.abs_re_le_norm (w-ρ)).trans he
  have hRe : -w.re≤‖ρ‖/4 := by
    simp only [Complex.sub_re] at herr
    have hh := neg_le_abs (w.re-ρ.re)
    linarith
  have htri : ‖ρ‖≤‖w‖+‖w-ρ‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le w (w-ρ)
  have hrn : 0<‖ρ‖ := hr.trans_le (Complex.re_le_norm ρ)
  nlinarith only [hcone,hRe,htri,he,hrn]

theorem same_right_square_root {w v : ℂ} (hw : 0<w.re) (hv : 0<v.re)
    (hs : w^2=v^2) : w=v := by
  have hp : (w-v)*(w+v)=0 := by linear_combination hs
  rcases mul_eq_zero.mp hp with hm|hm
  · exact sub_eq_zero.mp hm
  · have hr := congrArg Complex.re hm
    simp only [Complex.add_re,Complex.zero_re] at hr
    linarith

/-- Actual left Lambert rho selects the positive-real root of -2(X-i pi).
The desired inverse identity is derived from the actual source, continuous
uniformizer and local inverse. It is never an input. -/
theorem actual_horizon_uniformizer_inverse :
    ∃ε : ℝ,0<ε ∧ ∀X : ℂ,X.re<0 → ‖X-horizonCriticalPoint‖<ε →
      physicalOriginInverse (besselSecondSqrt (-2*horizonCriticalOffset X))=horizonCriticalRho X := by
  have hc := horizon_critical_collar_rho_zero
  have hfac : ∀ᶠ X : ℂ in horizonCriticalApproach,
      ‖uniformizerFactor (horizonCriticalRho X)-1‖<1/4 := by
    have h := (uniformizer_factor_continuous.tendsto.comp hc).sub_const 1
    rw [uniformizer_factor_zero,sub_self] at h
    exact h.norm.eventually_lt_const (by norm_num)
  have hsmall : ∀ᶠ X : ℂ in horizonCriticalApproach,‖horizonCriticalRho X‖<1/8 :=
    hc.norm.eventually_lt_const (by norm_num)
  have he : ∀ᶠ X : ℂ in horizonCriticalApproach,
      physicalOriginInverse (besselSecondSqrt (-2*horizonCriticalOffset X))=horizonCriticalRho X := by
    filter_upwards [horizon_critical_collar_left,horizon_critical_collar_local_log,
      hc.eventually physical_origin_inverse_left,hfac,hsmall] with X hX hlog hinv hf hs
    let ρ := horizonCriticalRho X
    let w := physicalOriginUniformizer ρ
    let v := besselSecondSqrt (-2*horizonCriticalOffset X)
    have hr : 0<ρ.re := physical_complex_rho_re_positive _ (horizon_critical_collar_source_disk X hX)
    have hphase : physicalOriginPhase ρ=horizonCriticalOffset X := hlog
    have hwsq : w^2= -2*horizonCriticalOffset X := by
      rw [physical_origin_uniformizer_square ρ hs.le,hphase]
    have hRe : 0<(-2*horizonCriticalOffset X).re := by
      simp [horizonCriticalOffset,horizonCriticalPoint,Complex.mul_re,Complex.mul_im]
      linarith
    have hclose : ‖w-ρ‖≤‖ρ‖/4 := by
      have hid : w-ρ=ρ*(uniformizerFactor ρ-1) := by dsimp [w,uniformizerFactor,physicalOriginUniformizer];ring
      rw [hid,norm_mul]
      exact (mul_le_mul_of_nonneg_left hf.le (norm_nonneg ρ)).trans_eq (by ring)
    have hw : 0<w.re := uniformizer_right_cone hr (by rw [hwsq];exact hRe) hclose
    have hvslit : -2*horizonCriticalOffset X∈Complex.slitPlane := Or.inl hRe
    have hvsq : v^2= -2*horizonCriticalOffset X := bessel_second_sqrt_sq hvslit
    have hv : 0<v.re := by
      have hn : 0≤v.re := bessel_bounds_sqrt_re_nonneg _
      have hp : 0<(v^2).re := by rw [hvsq];exact hRe
      have hpos : 0<v.re^2-v.im^2 := by simpa only [pow_two,Complex.mul_re] using hp
      nlinarith only [hn,hpos,sq_nonneg v.im]
    have hroot : w=v := same_right_square_root hw hv (hwsq.trans hvsq.symm)
    change physicalOriginInverse v=ρ
    rw [←hroot]
    exact hinv
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨ε,hε,fun X hX hn=>hb ⟨by simpa only [mem_ball,dist_eq_norm] using hn,hX⟩⟩

end RWZ.QNMFirstCorrection
