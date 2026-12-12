import RWZ.NonLatticeCutPoleEnergyState

namespace RWZ.NonLatticeCutPole.Energy
open Set Filter Complex
open NegativeRadialEnergy
open scoped Topology

noncomputable def wave (β : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ)))

theorem actual_wave_norm (β : ℝ) {x : ℝ} (hx : 0<x) :
    ‖wave β x‖=Real.exp (((β:ℝ)/2)*(-x+Real.log (1+x))) := by
  rw [wave,Complex.norm_exp]
  congr 1
  have he : (1:ℂ)- -(x:ℂ)=((1+x:ℝ):ℂ) := by push_cast;ring
  have hn : (β:ℂ)/2=(((β:ℝ)/2:ℝ):ℂ) := by push_cast;rfl
  rw [hn]
  have hnrm : ‖(1:ℂ)+(x:ℂ)‖=1+x := by
    have hc : (1:ℂ)+(x:ℂ)=((1+x:ℝ):ℂ) := by push_cast;rfl
    rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+x)]
  simp [NegativeRadialJost.phase,Complex.mul_re,Complex.log_re,he,hnrm,
    abs_of_pos (by linarith : 0<1+x)]

theorem actual_wave_decay {β : ℝ} (hN : 0<β) : Tendsto (wave β) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (exponential_power_decay (by positivity : 0<(β:ℝ)/2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (actual_wave_norm β hx).symm

/-- Actual absolute negative-infinity limits, not only normalized units. -/
theorem actual_negative_infinity_rows {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) :
    Tendsto (fun r : ℝ=>Left.value L β (r:ℂ)) atBot (𝓝 0) ∧
    Tendsto (fun r : ℝ=>Left.first L β (r:ℂ)) atBot (𝓝 0) := by
  have hu := Left.actual_negative_real_unit_rows hL hN
  have hw := actual_wave_decay hN
  have hv : Tendsto (fun x : ℝ=>Left.value L β (-(x:ℂ))) atTop (𝓝 0) := by
    have hh := hu.1.mul hw
    simp only [one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun x=>div_mul_cancel₀ _ (Complex.exp_ne_zero _))
  have hnu : (β:ℂ)/2≠0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne') (by norm_num)
  have hf : Tendsto (fun x : ℝ=>Left.first L β (-(x:ℂ))) atTop (𝓝 0) := by
    have hh := hu.2.mul (hw.const_mul ((β:ℂ)/2))
    simp only [mul_zero,one_mul] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun x=>div_mul_cancel₀ _ (mul_ne_zero hnu (Complex.exp_ne_zero _)))
  exact ⟨by simpa [Function.comp_def] using hv.comp tendsto_neg_atBot_atTop,
    by simpa [Function.comp_def] using hf.comp tendsto_neg_atBot_atTop⟩

end RWZ.NonLatticeCutPole.Energy
