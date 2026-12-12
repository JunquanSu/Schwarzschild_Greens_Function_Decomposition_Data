import RWZ.HorizonSplitResidueAnalytic

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 800000

theorem horizon_linear_parameter_tendsto (a z0 : ℂ) (ha : a ≠ 0) :
    Tendsto (fun z : ℂ => a*z) (𝓝[≠] z0) (𝓝[≠] (a*z0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((continuous_const.mul continuous_id).tendsto z0).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  change a*z ≠ a*z0
  exact fun he => hz (mul_left_cancel₀ ha he)

theorem horizon_meromorphic_linear_comp {f : ℂ → ℂ} (a z0 : ℂ) (ha : a ≠ 0)
    (hf : MeromorphicAt f (a*z0)) : MeromorphicAt (fun z => f (a*z)) z0 := by
  obtain ⟨n,hn⟩ := hf
  have hlin : AnalyticAt ℂ (fun z : ℂ => a*z) z0 := by fun_prop
  have hc : AnalyticAt ℂ (fun z : ℂ => (a*z-a*z0)^n*f (a*z)) z0 := by
    simpa only [Function.comp_apply,smul_eq_mul] using hn.comp hlin
  refine ⟨n,?_⟩
  convert (analyticAt_const.mul hc : AnalyticAt ℂ
    (fun z => ((a^n)⁻¹)*(((a*z-a*z0)^n)*f (a*z))) z0) using 1
  funext z
  simp only [smul_eq_mul]
  change (z-z0)^n*f (a*z) = (a^n)⁻¹*((a*z-a*z0)^n*f (a*z))
  rw [show a*z-a*z0 = a*(z-z0) by ring,mul_pow]
  simp only [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n ha),one_mul]

/-- Frequency reversal contributes the minus sign before the denominator
is evaluated. This is the PIA pole of the actual outgoing horizon factor. -/
theorem horizon_reflected_parameter_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*canonicalHorizon d (-s) X)
      (𝓝[≠] ((N:ℂ)/2))
      (𝓝 (-physicalSourceResidue d.w N*canonicalHorizon d ((N:ℂ)/2) X)) := by
  have hn : Tendsto (fun s : ℂ => -s) (𝓝[≠] ((N:ℂ)/2)) (𝓝[≠] (-((N:ℂ)/2))) := by
    simpa only [neg_one_mul] using horizon_linear_parameter_tendsto (-1) ((N:ℂ)/2) (by norm_num)
  have hr := canonical_horizon_residue d N hN X
  rw [neg_div] at hr
  have h := (hr.comp hn).neg
  simp only [Function.comp_apply] at h
  convert h using 1
  · funext s; ring
  · congr 1; ring

/-- k=i*s, s=-i*k. The residue Jacobian is +i. -/
theorem horizon_residue_s_to_k (f : ℂ → ℂ) (s0 R : ℂ)
    (hR : Tendsto (fun s : ℂ => (s-s0)*f s) (𝓝[≠] s0) (𝓝 R)) :
    Tendsto (fun k : ℂ => (k-Complex.I*s0)*f (-Complex.I*k))
      (𝓝[≠] (Complex.I*s0)) (𝓝 (Complex.I*R)) := by
  have hi : (-Complex.I)*(Complex.I*s0) = s0 := by
    rw [←mul_assoc,show (-Complex.I)*Complex.I=(1:ℂ) by simp,one_mul]
  have ht := horizon_linear_parameter_tendsto (-Complex.I) (Complex.I*s0) (by simp)
  rw [hi] at ht
  have h := (hR.comp ht).const_mul Complex.I
  simp only [Function.comp_apply] at h
  convert h using 1
  funext k
  have he : Complex.I*((-Complex.I*k)-s0) = k-Complex.I*s0 := by
    rw [mul_sub,←mul_assoc,show Complex.I*(-Complex.I)=(1:ℂ) by simp,one_mul]
  rw [←he]
  ring

end RWZ
