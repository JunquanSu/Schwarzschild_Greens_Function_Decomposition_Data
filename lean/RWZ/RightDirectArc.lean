import RWZ.RightDirectArcBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Actual signed arc limit, for the sufficient oriented distance window. -/
theorem right_direct_arc_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (η : ℝ) (hη : η = 1 ∨ η = -1)
    (hT : 0 < η*(|X-Y|-T)) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell η j T X Y θ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := right_direct_arc_density_bound p ell hell T X Y hX hY
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · exact Eventually.of_forall (fun j => arc_integral_bound hC.le
      (mul_pos hT (good_radius_positive j))
      (right_direct_arc_density_integrable p ell hell X Y hX hY hη j T)
      (fun θ _ => hb η hη j θ))
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop hT).const_div_atTop Real.pi).const_mul C

theorem right_direct_arc_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (η : ℝ) (hη : η = 1 ∨ η = -1)
    (hT : 0 < η*(|X-Y|-T)) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, ‖rightDirectArcDensity p ell η j T X Y θ‖)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := right_direct_arc_density_bound p ell hell T X Y hX hY
  apply squeeze_zero' (Eventually.of_forall (fun _ =>
    integral_nonneg_of_forall pi_pos.le (fun _ => norm_nonneg _)))
  · apply Eventually.of_forall
    intro j
    calc
      _ ≤ ∫ θ in (0:ℝ)..Real.pi, C*Real.exp (-((η*(|X-Y|-T))*goodRadius j)*Real.sin θ) := by
        apply integral_mono_on pi_pos.le
          (right_direct_arc_density_integrable p ell hell X Y hX hY hη j T).norm
          (by apply Continuous.intervalIntegrable; fun_prop)
        exact fun θ _ => hb η hη j θ
      _ = C*(∫ θ in (0:ℝ)..Real.pi, Real.exp (-((η*(|X-Y|-T))*goodRadius j)*Real.sin θ)) := integral_const_mul _ _
      _ ≤ C*(Real.pi/((η*(|X-Y|-T))*goodRadius j)) := mul_le_mul_of_nonneg_left
        (jordan_bound _ (mul_pos hT (good_radius_positive j))) hC.le
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop hT).const_div_atTop Real.pi).const_mul C

theorem right_direct_arc_upper_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < |X-Y|) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell 1 j T X Y θ)
      atTop (𝓝 0) :=
  right_direct_arc_vanishes p ell hell T X Y hX hY 1 (Or.inl rfl) (by linarith)

theorem right_direct_arc_lower_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : |X-Y| < T) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell (-1) j T X Y θ)
      atTop (𝓝 0) :=
  right_direct_arc_vanishes p ell hell T X Y hX hY (-1) (Or.inr rfl) (by linarith)

theorem right_direct_arc_upper_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < |X-Y|) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, ‖rightDirectArcDensity p ell 1 j T X Y θ‖)
      atTop (𝓝 0) :=
  right_direct_arc_absolute_vanishes p ell hell T X Y hX hY 1 (Or.inl rfl) (by linarith)

theorem right_direct_arc_lower_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : |X-Y| < T) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, ‖rightDirectArcDensity p ell (-1) j T X Y θ‖)
      atTop (𝓝 0) :=
  right_direct_arc_absolute_vanishes p ell hell T X Y hX hY (-1) (Or.inr rfl) (by linarith)

end RWZ
