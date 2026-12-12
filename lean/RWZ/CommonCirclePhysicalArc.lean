import RWZ.CommonCirclePhysicalArcBounds

namespace RWZ
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

/-- Actual absolute lower-arc estimate with a strict geometric time gap.
Both banks and their NIA discontinuity are included by piecewise
continuity. This is the full kernel, for every finite X,Y and either parity. -/
theorem actual_RWZ_full_lower_arc_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hT : |X|+|Y|<T) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (fullLowerDensity p ell hell n T X Y) volume 0 Real.pi ∧
      (∫ θ in (0:ℝ)..Real.pi, ‖fullLowerDensity p ell hell n T X Y θ‖)≤
        C*(Real.pi/((T-(|X|+|Y|))*goodRadius n)) := by
  obtain ⟨C,hC,hb⟩ := actual_RWZ_full_green_lower_circles p ell hell
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn
  have hi := full_lower_density_integrable_of_nonzero p ell hell n T X Y (by
    intro σ hσ θ hθ hd
    have him : (rightDirectArcK (-1) n θ).im≤0 := by
      rw [full_lower_k_im]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (good_radius_positive n).le)
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hd' : 0≤σ*(rightDirectArcK (-1) n θ).re := by
      simpa only [rightDirectArcS,right_direct_arc_damping_re] using hd
    exact (hn σ _ hσ him hd' (full_lower_k_norm n θ) X Y).1)
  have he := full_lower_density_envelope_of_bound p ell hell n T X Y C hC.le
    (fun σ k hσ him hd hnorm=>(hn σ k hσ him hd hnorm X Y).2)
  refine ⟨hi,?_⟩
  calc
    _≤∫ θ in (0:ℝ)..Real.pi, C*Real.exp (-((T-(|X|+|Y|))*goodRadius n)*Real.sin θ) := by
      exact intervalIntegral.integral_mono_on Real.pi_pos.le hi.norm
        (by apply Continuous.intervalIntegrable;fun_prop) he
    _=C*(∫ θ in (0:ℝ)..Real.pi, Real.exp (-((T-(|X|+|Y|))*goodRadius n)*Real.sin θ)) :=
      intervalIntegral.integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left
      (jordan_bound _ (mul_pos (sub_pos.mpr hT) (good_radius_positive n))) hC.le

/-- Full physical lower-circle integrals vanish for T>|X|+|Y|, with
absolute convergence in the angular parameter. This does not assert any
of the equality cases, or replace this common sequence by arbitrary radii. -/
theorem actual_RWZ_full_lower_arc_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hT : |X|+|Y|<T) :
    Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖fullLowerDensity p ell hell n T X Y θ‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, fullLowerDensity p ell hell n T X Y θ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := actual_RWZ_full_lower_arc_bound p ell hell T X Y hT
  have habs : Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi,
      ‖fullLowerDensity p ell hell n T X Y θ‖) atTop (𝓝 0) := by
    apply _root_.squeeze_zero' (g:=fun n : ℕ=>C*(Real.pi/((T-(|X|+|Y|))*goodRadius n)))
      (Eventually.of_forall fun n=>intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
        (fun θ=>norm_nonneg _)) (hb.mono (fun _ hn=>hn.2))
    simpa only [mul_zero] using ((good_radius_atTop.const_mul_atTop (sub_pos.mpr hT)).const_div_atTop Real.pi).const_mul C
  refine ⟨habs,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact _root_.squeeze_zero (fun n=>norm_nonneg _)
    (fun n=>intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le) habs

end RWZ
