import RWZ.HorizonArcDirect

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-- Counterclockwise upper semicircle from +R_j to -R_j. -/
noncomputable def horizonArcFrontUpperK (j : ℕ) (θ : ℝ) : ℂ :=
  (goodRadius j:ℂ)*Complex.exp (Complex.I*(θ:ℂ))

noncomputable def horizonArcFrontUpperS (j : ℕ) (θ : ℝ) : ℂ :=
  -Complex.I*horizonArcFrontUpperK j θ

theorem horizon_arc_front_upper_k_lower (j : ℕ) (θ : ℝ) :
    horizonArcFrontUpperK j θ = horizonArcLowerK j (-θ) := by
  simp only [horizonArcFrontUpperK,horizonArcLowerK,Complex.ofReal_neg,neg_mul_neg]

theorem horizon_arc_front_upper_s_lower (j : ℕ) (θ : ℝ) :
    horizonArcFrontUpperS j θ = horizonArcLowerS j (-θ) := by
  unfold horizonArcFrontUpperS horizonArcLowerS
  rw [horizon_arc_front_upper_k_lower]

theorem horizon_arc_front_upper_norm (j : ℕ) (θ : ℝ) :
    ‖horizonArcFrontUpperS j θ‖ = goodRadius j := by
  rw [horizon_arc_front_upper_s_lower]
  exact horizon_arc_lower_norm j (-θ)

theorem horizon_arc_front_upper_real (j : ℕ) (θ : ℝ) :
    (horizonArcFrontUpperS j θ).re = goodRadius j*sin θ := by
  rw [horizon_arc_front_upper_s_lower,horizon_arc_lower_real,sin_neg]
  ring

/-- The upper tangent is dk/dtheta=ik=-s, opposite to the lower tangent. -/
theorem horizon_arc_front_upper_tangent (j : ℕ) (θ : ℝ) :
    HasDerivAt (horizonArcFrontUpperK j) (-horizonArcFrontUpperS j θ) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp).const_mul (goodRadius j:ℂ)
  convert h using 1
  simp only [horizonArcFrontUpperS,horizonArcFrontUpperK,id_eq,Complex.ofReal_one]
  ring

/-- Actual direct component with its Fourier factor and actual upper tangent.
All results concern this component, without a full-kernel zero extension. -/
noncomputable def horizonArcFrontUpperDensity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (horizonArcFrontUpperS j θ*(T:ℂ))*
    horizonDirectSplit (horizonArcExpansion p ell hell) (horizonArcFrontUpperS j θ) X Y*
      (-horizonArcFrontUpperS j θ)

theorem horizon_arc_front_upper_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) :
    horizonArcFrontUpperDensity p ell hell j T X Y θ =
      Complex.exp (-Complex.I*horizonArcFrontUpperK j θ*T)*
        horizonDirectSplitK (horizonArcExpansion p ell hell) (horizonArcFrontUpperK j θ) X Y*
          (Complex.I*horizonArcFrontUpperK j θ) := by
  simp only [horizonArcFrontUpperDensity,horizonArcFrontUpperS,horizonDirectSplitK,
    neg_mul,neg_neg]

theorem horizon_arc_front_upper_neg_lower (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) :
    horizonArcFrontUpperDensity p ell hell j T X Y θ =
      -horizonArcDirectDensity p ell hell j T X Y (-θ) := by
  unfold horizonArcFrontUpperDensity horizonArcDirectDensity
  rw [horizon_arc_front_upper_s_lower]
  ring

theorem horizon_arc_front_upper_density_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) :
    horizonArcFrontUpperDensity p ell hell j T X Y θ =
      (1/2:ℂ)*Complex.exp (horizonArcFrontUpperS j θ*((T-|X-Y|):ℝ))*
        horizonArcEnvelope p ell hell (horizonArcFrontUpperS j θ) (min X Y)*
        horizonArcEnvelope p ell hell (-horizonArcFrontUpperS j θ) (max X Y) := by
  rw [horizon_arc_front_upper_neg_lower,horizon_arc_direct_density_factor,
    horizon_arc_front_upper_s_lower]
  ring

theorem horizon_arc_front_upper_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    Continuous (horizonArcFrontUpperDensity p ell hell j T X Y) := by
  have hc := ((horizon_arc_direct_density_continuous p ell hell j T X Y hX hY).comp continuous_neg).neg
  convert hc using 1
  funext θ
  exact horizon_arc_front_upper_neg_lower p ell hell j T X Y θ

theorem horizon_arc_front_upper_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ θ : ℝ,
      ‖horizonArcFrontUpperDensity p ell hell j T X Y θ‖ ≤
        C*exp (-((|X-Y|-T)*goodRadius j)*sin θ) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_direct_density_bound p ell hell T X Y hX hY
  refine ⟨C,hC,?_⟩
  intro j θ
  rw [horizon_arc_front_upper_neg_lower,norm_neg]
  have he : -((T-|X-Y|)*goodRadius j)*sin (-θ) = -((|X-Y|-T)*goodRadius j)*sin θ := by
    rw [sin_neg]; ring
  simpa only [he] using hb j (-θ)

/-- Actual direct upper arc: a sufficient strict window only. -/
theorem horizon_arc_front_direct_upper_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) (hT : T < |X-Y|) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcFrontUpperDensity p ell hell j T X Y θ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_front_upper_bound p ell hell T X Y hX hY
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · exact Eventually.of_forall (fun j => arc_integral_bound hC.le
      (mul_pos (sub_pos.mpr hT) (good_radius_positive j))
      ((horizon_arc_front_upper_continuous p ell hell j T X Y hX hY).intervalIntegrable 0 π)
      (fun θ _ => hb j θ))
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop (sub_pos.mpr hT)).const_div_atTop π).const_mul C

theorem horizon_arc_front_direct_upper_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : X < 0) (hY : Y < 0) (hT : T < |X-Y|) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonArcFrontUpperDensity p ell hell j T X Y θ‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_front_upper_bound p ell hell T X Y hX hY
  apply squeeze_zero' (Eventually.of_forall (fun _ =>
    integral_nonneg_of_forall pi_pos.le (fun _ => norm_nonneg _)))
  · apply Eventually.of_forall
    intro j
    calc
      _ ≤ ∫ θ in (0:ℝ)..π, C*exp (-((|X-Y|-T)*goodRadius j)*sin θ) := by
        apply integral_mono_on pi_pos.le
          ((horizon_arc_front_upper_continuous p ell hell j T X Y hX hY).norm.intervalIntegrable 0 π)
          (by apply Continuous.intervalIntegrable; fun_prop)
        exact fun θ _ => hb j θ
      _ = C*(∫ θ in (0:ℝ)..π, exp (-((|X-Y|-T)*goodRadius j)*sin θ)) := integral_const_mul _ _
      _ ≤ C*(π/((|X-Y|-T)*goodRadius j)) := mul_le_mul_of_nonneg_left
        (jordan_bound _ (mul_pos (sub_pos.mpr hT) (good_radius_positive j))) hC.le
  · simpa only [mul_zero] using
      ((good_radius_atTop.const_mul_atTop (sub_pos.mpr hT)).const_div_atTop π).const_mul C

end RWZ
