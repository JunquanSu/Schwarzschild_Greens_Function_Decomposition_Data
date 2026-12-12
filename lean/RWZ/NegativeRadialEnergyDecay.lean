import RWZ.NegativeRadialContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

noncomputable def wave (N : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ)))

theorem actual_wave_norm (N : ℕ) {x : ℝ} (hx : 0<x) :
    ‖wave N x‖=Real.exp (((N:ℝ)/2)*(-x+Real.log (1+x))) := by
  rw [wave,Complex.norm_exp]
  congr 1
  have he : (1:ℂ)- -(x:ℂ)=((1+x:ℝ):ℂ) := by push_cast;ring
  have hn : (N:ℂ)/2=(((N:ℝ)/2:ℝ):ℂ) := by push_cast;rfl
  rw [hn]
  have hnrm : ‖(1:ℂ)+(x:ℂ)‖=1+x := by
    have hc : (1:ℂ)+(x:ℂ)=((1+x:ℝ):ℂ) := by push_cast;rfl
    rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+x)]
  simp [NegativeRadialJost.phase,Complex.mul_re,Complex.log_re,he,hnrm,
    abs_of_pos (by linarith : 0<1+x)]

theorem exponential_power_decay {v : ℝ} (hv : 0<v) :
    Tendsto (fun x : ℝ=>Real.exp (v*(-x+Real.log (1+x)))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero v v hv).comp
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  have hc := ht.const_mul (Real.exp v)
  simp only [mul_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Real.exp v*((1+x)^v*Real.exp (-v*(1+x)))=Real.exp (v*(-x+Real.log (1+x)))
  rw [Real.rpow_def_of_pos (by linarith : 0<1+x),←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem actual_wave_decay {N : ℕ} (hN : 0<N) : Tendsto (wave N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (exponential_power_decay (by positivity : 0<(N:ℝ)/2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (actual_wave_norm N hx).symm

/-- Actual absolute negative-infinity limits, not only normalized units. -/
theorem actual_negative_infinity_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    Tendsto (fun r : ℝ=>NegativeRadialContinuation.value L N (r:ℂ)) atBot (𝓝 0) ∧
    Tendsto (fun r : ℝ=>NegativeRadialContinuation.first L N (r:ℂ)) atBot (𝓝 0) := by
  have hu := NegativeRadialContinuation.actual_negative_real_unit_rows hL hN
  have hw := actual_wave_decay hN
  have hv : Tendsto (fun x : ℝ=>NegativeRadialContinuation.value L N (-(x:ℂ))) atTop (𝓝 0) := by
    have hh := hu.1.mul hw
    simp only [one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun x=>div_mul_cancel₀ _ (Complex.exp_ne_zero _))
  have hnu : (N:ℂ)/2≠0 := div_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (by norm_num)
  have hf : Tendsto (fun x : ℝ=>NegativeRadialContinuation.first L N (-(x:ℂ))) atTop (𝓝 0) := by
    have hh := hu.2.mul (hw.const_mul ((N:ℂ)/2))
    simp only [mul_zero,one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun x=>div_mul_cancel₀ _ (mul_ne_zero hnu (Complex.exp_ne_zero _)))
  exact ⟨by simpa [Function.comp_def] using hv.comp tendsto_neg_atBot_atTop,
    by simpa [Function.comp_def] using hf.comp tendsto_neg_atBot_atTop⟩

end RWZ.NegativeRadialEnergy
