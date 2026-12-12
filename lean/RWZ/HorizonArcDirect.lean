import RWZ.HorizonArcContour

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem horizon_arc_direct_density_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    Continuous (horizonArcDirectDensity p ell hell j T X Y) := by
  have hm : min X Y < 0 := (min_le_left X Y).trans_lt hX
  have hM : max X Y < 0 := max_lt hX hY
  have hF := horizon_arc_envelope_loop_continuous p ell hell _ hm j _
    (horizon_arc_lower_continuous j) (horizon_arc_lower_norm j)
  have hG := horizon_arc_envelope_loop_continuous p ell hell _ hM j _
    (horizon_arc_lower_continuous j).neg (fun θ => by simpa only [norm_neg] using horizon_arc_lower_norm j θ)
  have hE : Continuous (fun θ => Complex.exp (horizonArcLowerS j θ*((T-|X-Y|):ℝ))) :=
    ((horizon_arc_lower_continuous j).mul continuous_const).cexp
  convert (((continuous_const.mul hE).mul hF).mul hG) using 1
  funext θ
  exact horizon_arc_direct_density_factor p ell hell j T X Y θ

/-- The direct actual split obeys the distance gap on the whole semicircle,
including its real endcaps. No physical envelope or matching premise occurs. -/
theorem horizon_arc_direct_density_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ θ : ℝ,
      ‖horizonArcDirectDensity p ell hell j T X Y θ‖ ≤
        C*exp (-((T-|X-Y|)*goodRadius j)*sin θ) := by
  have hm : min X Y < 0 := (min_le_left X Y).trans_lt hX
  have hM : max X Y < 0 := max_lt hX hY
  obtain ⟨B,K0,K1,hB,hK0,hK1,hF⟩ := horizon_arc_physical_envelope p ell hell _ hm
  obtain ⟨D,L0,L1,hD,hL0,hL1,hG⟩ := horizon_arc_physical_envelope p ell hell _ hM
  refine ⟨B*D/2,by positivity,?_⟩
  intro j θ
  have hf := (hF j _ (horizon_arc_lower_norm j θ)).1
  have hg := (hG j (-horizonArcLowerS j θ) (by simpa only [norm_neg] using horizon_arc_lower_norm j θ)).1
  have he : ‖Complex.exp (horizonArcLowerS j θ*((T-|X-Y|):ℝ))‖ =
      exp (-((T-|X-Y|)*goodRadius j)*sin θ) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      horizon_arc_lower_real]
    congr 1
    ring
  rw [horizon_arc_direct_density_factor,norm_mul,norm_mul,norm_mul,he]
  norm_num only [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
  calc
    _ ≤ ((1/2:ℝ)*exp (-((T-|X-Y|)*goodRadius j)*sin θ)*B)*D := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hg (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Region-II direct condition: actual left-point lower semicircle vanishes
for T>|X-Y| along the explicitly separated radii. This is stronger than
requiring T>|X|+|Y| and does not use Bessel/global matching. -/
theorem horizon_arc_direct_lower_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) (hT : |X-Y| < T) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcDirectDensity p ell hell j T X Y θ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_direct_density_bound p ell hell T X Y hX hY
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · apply Eventually.of_forall
    intro j
    exact arc_integral_bound hC.le (mul_pos (sub_pos.mpr hT) (good_radius_positive j))
      ((horizon_arc_direct_density_continuous p ell hell j T X Y hX hY).intervalIntegrable 0 π)
      (fun θ _ => hb j θ)
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop (sub_pos.mpr hT)).const_div_atTop π).const_mul C

/-- Even the absolute angular integral tends to zero in the same strict
distance domain; no conditional cancellation between angles is needed. -/
theorem horizon_arc_direct_lower_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) (hT : |X-Y| < T) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonArcDirectDensity p ell hell j T X Y θ‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_direct_density_bound p ell hell T X Y hX hY
  apply squeeze_zero' (Eventually.of_forall (fun _ =>
    integral_nonneg_of_forall pi_pos.le (fun _ => norm_nonneg _)))
  · apply Eventually.of_forall
    intro j
    calc
      _ ≤ ∫ θ in (0:ℝ)..π, C*exp (-((T-|X-Y|)*goodRadius j)*sin θ) := by
        apply integral_mono_on pi_pos.le
          ((horizon_arc_direct_density_continuous p ell hell j T X Y hX hY).norm.intervalIntegrable 0 π)
          (by apply Continuous.intervalIntegrable; fun_prop)
        exact fun θ _ => hb j θ
      _ = C*(∫ θ in (0:ℝ)..π, exp (-((T-|X-Y|)*goodRadius j)*sin θ)) := integral_const_mul _ _
      _ ≤ C*(π/((T-|X-Y|)*goodRadius j)) := mul_le_mul_of_nonneg_left
        (jordan_bound _ (mul_pos (sub_pos.mpr hT) (good_radius_positive j))) hC.le
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop (sub_pos.mpr hT)).const_div_atTop π).const_mul C

end RWZ
