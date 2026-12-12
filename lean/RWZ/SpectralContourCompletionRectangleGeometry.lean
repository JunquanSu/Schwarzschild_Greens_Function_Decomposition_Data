import RWZ.CommonCirclePhysicalParity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric
open scoped Topology

/-- Frequency geometry of the LOWER rectangular outer boundary. -/
def RectangleFrequency (n : ℕ) (s : ℂ) : Prop :=
  s.re≤0 ∧ (|s.im|=goodRadius n ∨ s.re= -goodRadius n)

theorem rectangle_bottom_exp_re (n : ℕ) (u : ℝ) :
    (Complex.exp (-(4*Real.pi:ℂ)*((u:ℂ)-I*(goodRadius n:ℂ)))).re=0 := by
  have hi : (-(4*Real.pi:ℂ)*((u:ℂ)-I*(goodRadius n:ℂ))).im=4*Real.pi*goodRadius n := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [Complex.exp_re,hi,(good_radius_phase n).2,mul_zero]

theorem rectangle_bottom_model (n : ℕ) (u : ℝ) :
    1≤‖incidenceModel ((u:ℂ)-I*(goodRadius n:ℂ))‖ ∧
      1≤‖1-Complex.exp (-(4*Real.pi:ℂ)*((u:ℂ)-I*(goodRadius n:ℂ)))‖ := by
  have hm : (incidenceModel ((u:ℂ)-I*(goodRadius n:ℂ))).re=1 := by
    rw [incidenceModel,Complex.add_re,Complex.mul_re,rectangle_bottom_exp_re]
    norm_num
  have hf : (1-Complex.exp (-(4*Real.pi:ℂ)*((u:ℂ)-I*(goodRadius n:ℂ)))).re=1 := by
    rw [Complex.sub_re,rectangle_bottom_exp_re]
    norm_num
  exact ⟨hm ▸ Complex.re_le_norm _,hf ▸ Complex.re_le_norm _⟩

theorem rectangle_model_separation (n : ℕ) {u b : ℝ}
    (hside : u=goodRadius n ∨ b=goodRadius n)
    (hlarge : Real.log 12/(4*Real.pi)≤goodRadius n) :
    3/4≤‖incidenceModel ((u:ℂ)-I*(b:ℂ))‖ := by
  rcases hside with hu|hb
  · exact incidence_model_far u b (hu ▸ hlarge)
  · subst b
    linarith [(rectangle_bottom_model n u).1]

theorem rectangle_monodromy_gap_right (n : ℕ) {u b : ℝ}
    (hside : u=goodRadius n ∨ b=goodRadius n)
    (hlarge : Real.log 2/(4*Real.pi)≤goodRadius n) :
    (1/2)*Real.exp (2*Real.pi*u)≤‖horizonMonodromyDifference ((u:ℂ)-I*(b:ℂ))‖ := by
  rcases hside with hu|hb
  · have hk : Real.log 2/(4*Real.pi)≤(((u:ℂ)-I*(b:ℂ))).re := by
      simpa only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,hu] using hlarge
    have hh := horizon_monodromy_gap_far (k:=(u:ℂ)-I*(b:ℂ)) hk
    simpa only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] using hh
  · subst b
    rw [horizon_monodromy_difference_norm]
    have he : (((u:ℂ)-I*(goodRadius n:ℂ))).re=u := by simp
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (rectangle_bottom_model n u).2
      (Real.exp_pos (2*Real.pi*u)).le
    linarith [Real.exp_pos (2*Real.pi*u)]

end RWZ.SpectralContourCompletion
