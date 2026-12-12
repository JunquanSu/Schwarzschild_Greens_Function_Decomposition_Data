import RWZ.LowFrequencyAmplitudeAngularGeometry
import RWZ.LowFrequencyAmplitudeLateralUnit

namespace RWZ
open Set Filter Complex ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeBankEta (A ν : ℝ) : ℝ :=
  lowFrequencyAmplitudeAngularEta A ν+Real.pi*ν

theorem low_frequency_amplitude_bank_eta_zero (A : ℝ) :
    Tendsto (lowFrequencyAmplitudeBankEta A) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ν : ℝ => Real.pi*ν) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 (0:ℝ)) (𝓝 0)).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul Real.pi
  simpa only [lowFrequencyAmplitudeBankEta,add_zero] using
    (low_frequency_amplitude_angular_eta_zero A).add ht

/-- ALL small-frequency angular directions in the compatible actual bank,
on its physical half-ray t>=0. The scaled inverse radius stays in a relative
RIGHT half-plane cone. No frequency-angle restriction near NIA is assumed.
This is geometric control only, not an angular UP matching assertion. -/
theorem low_frequency_amplitude_bank_actual_geometry (A : ℝ) (hA : 0<A)
    {ν : ℝ} (hν : 0<ν) (hν1 : ν≤1) {s : ℂ} (hsn : ‖s‖=ν)
    {σ : ℝ} (_hσ : σ=1 ∨ σ= -1) (hd : 0≤(damping s σ).re) {t : ℝ} (ht : 0≤t) :
    -lowFrequencyAmplitudeBankEta A ν*(1+‖s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖) ≤
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)).re := by
  let Z := exteriorRayPoint A 0 σ t
  let r := exteriorAnalyticRho Z
  have hZA : Z.re=A := by simp [Z,exterior_ray_re]
  have hZ : Z ∈ exteriorAnalyticDomain := Or.inl (by change 0<Z.re; rw [hZA]; exact hA)
  have hi := exterior_analytic_inverse Z hZ
  have him : r.im+Complex.arg (r-1)=σ*t := by
    have hh := congrArg Complex.im hi.2
    rw [exterior_tortoise_im] at hh
    change r.im+Complex.arg (r-1)=Z.im at hh
    have hz : Z.im=σ*t := by simp [Z,exteriorRayPoint]
    exact hh.trans hz
  have hg := low_frequency_amplitude_angular_scaled_geometry A hν hν1 hZ hZA
  have hw : ‖-(ν:ℂ)*r‖=‖s*r‖ := by simp [norm_mul,Real.norm_eq_abs,abs_of_pos hν,hsn]
  have hr : |(-(ν:ℂ)*r).re|=ν*|r.re| := by simp [Complex.mul_re,abs_mul,abs_of_pos hν]
  change |(-(ν:ℂ)*r).re| ≤ lowFrequencyAmplitudeAngularEta A ν*(1+‖-(ν:ℂ)*r‖) at hg
  rw [hr,hw] at hg
  have hrea : -(s.re*r.re) ≤ ν*|r.re| := by
    calc
      _ ≤ |s.re*r.re| := neg_le_abs _
      _ = |s.re| * |r.re| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [hsn] using Complex.abs_re_le_norm s) (abs_nonneg _)
  have hims : |s.im| ≤ ν := by simpa only [hsn] using Complex.abs_im_le_norm s
  have harg := Complex.abs_arg_le_pi (r-1)
  have hprod : -(s.im*Complex.arg (r-1)) ≤ ν*Real.pi :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hims harg (abs_nonneg _) hν.le)
  have hd' : 0≤ -s.im*σ := by simpa [damping,speed,Complex.mul_re] using hd
  have hex : s.im*r.im=s.im*σ*t-s.im*Complex.arg (r-1) := by linear_combination s.im*him
  have hIm : s.im*r.im ≤ ν*Real.pi := by
    rw [hex]
    nlinarith [mul_nonneg hd' ht]
  change -lowFrequencyAmplitudeBankEta A ν*(1+‖s*r‖) ≤ (s*r).re
  rw [Complex.mul_re]
  unfold lowFrequencyAmplitudeBankEta
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hν.le) (norm_nonneg (s*r))]

end RWZ
