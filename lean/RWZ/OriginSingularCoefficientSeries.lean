import RWZ.OriginSingularEndpointState

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originConvolution (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), a k*b (n-k)

private theorem scalar_series_product {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0) :
    HasFPowerSeriesAt (fun z => f z*g z)
      (FormalMultilinearSeries.ofScalars ℂ (originConvolution a b)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ b
  have hna : ∀ᶠ z : ℂ in 𝓝 0, Summable (fun n => ‖a n*z^n‖) := by
    filter_upwards [EMetric.ball_mem_nhds (0:ℂ) hf.radius_pos] with z hz
    simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using p.summable_norm_apply (x:=z) hz
  have hnb : ∀ᶠ z : ℂ in 𝓝 0, Summable (fun n => ‖b n*z^n‖) := by
    filter_upwards [EMetric.ball_mem_nhds (0:ℂ) hg.radius_pos] with z hz
    simpa only [q,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using q.summable_norm_apply (x:=z) hz
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hf,hasFPowerSeriesAt_iff.mp hg,hna,hnb] with z hfa hgb hza hzb
  have hfa' : HasSum (fun n => a n*z^n) (f z) := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm] using hfa
  have hgb' : HasSum (fun n => b n*z^n) (g z) := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm] using hgb
  have hm := hasSum_sum_range_mul_of_summable_norm hza hzb
  rw [hfa'.tsum_eq,hgb'.tsum_eq] at hm
  have he (n : ℕ) : originConvolution a b n*z^n =
      ∑ k ∈ Finset.range (n+1), (a k*z^k)*(b (n-k)*z^(n-k)) := by
    rw [originConvolution,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by have hh := Finset.mem_range.mp hk; omega
    calc
      _ = a k*b (n-k)*(z^k*z^(n-k)) := by rw [←pow_add,Nat.add_sub_of_le hkn]
      _ = _ := by ring
  have he2 : (fun n : ℕ => z^n • (FormalMultilinearSeries.ofScalars ℂ (originConvolution a b)).coeff n) =
      (fun n => ∑ k ∈ Finset.range (n+1), (a k*z^k)*(b (n-k)*z^(n-k))) := by
    funext n
    simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
    rw [mul_comm,he n]
  rw [he2]
  simpa only [zero_add] using hm

theorem origin_regular_actual_series (L : ℝ) (ν : ℂ) :
    HasFPowerSeriesAt (originRegularSum L ν)
      (FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [origin_local_convergence L ν] with z hz
  simpa only [FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm,originRegularSum] using
    (origin_regular_sum_summable L ν z hz).of_norm.hasSum

private theorem origin_singular_slope_iterate (L : ℝ) (ν : ℂ) (n : ℕ) :
    originSingularSlope L ν n = ((Function.swap dslope (0:ℂ))^[n]) (originSingularFactor L ν) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [originSingularSlope,ih,Function.iterate_succ_apply']

theorem origin_singular_actual_series (L : ℝ) (ν : ℂ) :
    HasFPowerSeriesAt (originSingularFactor L ν)
      (FormalMultilinearSeries.ofScalars ℂ (originSingularCoefficient L ν)) 0 := by
  obtain ⟨p,hp⟩ := origin_singular_factor_analytic L ν
  have he (n : ℕ) : originSingularCoefficient L ν n = p.coeff n := by
    have hh := (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero (fun _ => 1)
    change (FormalMultilinearSeries.fslope^[n] p).coeff 0 =
      ((Function.swap dslope (0:ℂ))^[n]) (originSingularFactor L ν) 0 at hh
    rw [FormalMultilinearSeries.coeff_iterate_fslope,zero_add] at hh
    simpa only [originSingularCoefficient,origin_singular_slope_iterate] using hh.symm
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hp] with z hz
  simpa only [FormalMultilinearSeries.coeff_ofScalars,he] using hz

def originLinearCoefficient (n : ℕ) : ℂ := if n=0 then -1 else if n=1 then 1 else 0

private theorem origin_linear_actual_series : HasFPowerSeriesAt (fun z : ℂ => z-1)
    (FormalMultilinearSeries.ofScalars ℂ originLinearCoefficient) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [] with z
  have h0 : HasSum (fun n : ℕ => if n=0 then (-1:ℂ) else 0) (-1) := by
    convert hasSum_single 0 (fun n hn => if_neg hn) using 1
  have h1 : HasSum (fun n : ℕ => if n=1 then z else 0) z := by
    convert hasSum_single 1 (fun n hn => if_neg hn) using 1
  convert h0.add h1 using 1
  · funext n
    simp only [FormalMultilinearSeries.coeff_ofScalars,originLinearCoefficient,smul_eq_mul]
    by_cases hn0 : n=0
    · subst n; simp
    · by_cases hn1 : n=1
      · subst n; simp
      · simp [hn0,hn1]
  · simp only [zero_add]; ring

/-- Actual inverse-factor identity forces exact finite coefficient equations. -/
theorem origin_singular_coefficient_constraint (L : ℝ) (ν : ℂ) (n : ℕ) :
    originConvolution (originSingularCoefficient L ν)
      (originConvolution originLinearCoefficient
        (originConvolution (originRegularCoeff L ν) (originRegularCoeff L ν))) n =
      (if n=0 then 1 else 0) := by
  have hG := origin_regular_actual_series L ν
  have hA := origin_singular_actual_series L ν
  have hp := scalar_series_product hA (scalar_series_product origin_linear_actual_series (scalar_series_product hG hG))
  have he : (fun z => originSingularFactor L ν z*((z-1)*(originRegularSum L ν z*originRegularSum L ν z)))
      =ᶠ[𝓝 0] (fun _ => (1:ℂ)) := by
    have hg : ∀ᶠ z : ℂ in 𝓝 0, originRegularSum L ν z ≠ 0 :=
      (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt.tendsto.eventually_ne
        (by rw [origin_regular_sum_zero]; norm_num)
    have h1 : ∀ᶠ z : ℂ in 𝓝 0, z-1 ≠ 0 :=
      (continuous_id.sub continuous_const).tendsto 0 |>.eventually_ne (by norm_num)
    filter_upwards [hg,h1] with z hgz hz1
    unfold originSingularFactor
    rw [←pow_two]
    exact one_div_mul_cancel (mul_ne_zero hz1 (pow_ne_zero 2 hgz))
  have hc : HasFPowerSeriesAt (fun _ : ℂ => (1:ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => if n=0 then (1:ℂ) else 0)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [] with z
    convert hasSum_single 0 (fun n hn => ?_) using 1
    · simp only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
      simp
    · simp only [FormalMultilinearSeries.coeff_ofScalars,if_neg hn,mul_zero,smul_zero]
  have hpOne := hp.congr he
  have hq := hpOne.eq_formalMultilinearSeries hc
  have hh := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) hq
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hh

end RWZ
