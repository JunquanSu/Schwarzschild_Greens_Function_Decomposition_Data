import RWZ.PhysicalBesselFirstVariationJet

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_cleared_local_second (L : ℝ) :
    deriv (deriv (physicalBesselClearedLocal L)) 0 = 0 := by
  have hc : Tendsto physicalOriginInverse (𝓝 0) (𝓝 0) := by
    simpa only [physical_origin_inverse_zero] using physical_origin_inverse_derivative_zero.continuousAt.tendsto
  have heq : deriv (physicalBesselClearedLocal L) =ᶠ[𝓝 0]
      (fun w : ℂ => deriv (physicalBesselClearedRadial L) (physicalOriginInverse w)*deriv physicalOriginInverse w) := by
    filter_upwards [hc.eventually (physical_bessel_cleared_radial_analytic L).eventually_analyticAt,
      physical_origin_inverse_analytic_zero.eventually_analyticAt] with w ha hi
    have hd := ha.differentiableAt.hasDerivAt.comp w hi.differentiableAt.hasDerivAt
    exact hd.deriv
  have hF : HasDerivAt (deriv (physicalBesselClearedRadial L)) ((2/3:ℂ)*(1-(L:ℂ)))
      (physicalOriginInverse 0) := by
    rw [physical_origin_inverse_zero]
    simpa only [physical_bessel_cleared_radial_second] using
      (physical_bessel_cleared_radial_analytic L).deriv.differentiableAt.hasDerivAt
  have hI : HasDerivAt (deriv physicalOriginInverse) (-2/3:ℂ) 0 := by
    simpa only [physical_bessel_inverse_second] using
      physical_origin_inverse_analytic_zero.deriv.differentiableAt.hasDerivAt
  have hd := (hF.comp (0:ℂ) physical_origin_inverse_derivative_zero).mul hI
  change HasDerivAt (fun w : ℂ => deriv (physicalBesselClearedRadial L) (physicalOriginInverse w)*
    deriv physicalOriginInverse w) _ 0 at hd
  rw [heq.deriv_eq,hd.deriv]
  simp only [Function.comp_apply,physical_origin_inverse_zero,
    (physical_bessel_cleared_radial_derivative L).deriv,physical_origin_inverse_derivative_zero.deriv]
  ring

private theorem origin_analytic_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨r,hr,ha⟩ := hf.exists_ball_analyticOnNhd
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) hr)).2 ha.differentiableOn
  exact hd.analyticOnNhd isOpen_ball 0 (by simpa only [mem_ball,dist_self] using hr)

noncomputable def physicalBesselFirstSlope (L : ℝ) : ℂ → ℂ := dslope (physicalBesselClearedLocal L) 0
noncomputable def physicalBesselSecondSlope (L : ℝ) : ℂ → ℂ := dslope (physicalBesselFirstSlope L) 0
noncomputable def physicalBesselLaurentFactor (L : ℝ) : ℂ → ℂ := dslope (physicalBesselSecondSlope L) 0

theorem physical_bessel_first_slope_analytic (L : ℝ) : AnalyticAt ℂ (physicalBesselFirstSlope L) 0 :=
  origin_analytic_dslope (physical_bessel_cleared_local_analytic L)

theorem physical_bessel_second_slope_analytic (L : ℝ) : AnalyticAt ℂ (physicalBesselSecondSlope L) 0 :=
  origin_analytic_dslope (physical_bessel_first_slope_analytic L)

theorem physical_bessel_laurent_factor_analytic (L : ℝ) : AnalyticAt ℂ (physicalBesselLaurentFactor L) 0 :=
  origin_analytic_dslope (physical_bessel_second_slope_analytic L)

theorem physical_bessel_first_slope_zero (L : ℝ) : physicalBesselFirstSlope L 0 = 1-(L:ℂ) := by
  rw [physicalBesselFirstSlope,dslope_same,(physical_bessel_cleared_local_derivative L).deriv]

theorem physical_bessel_second_slope_zero (L : ℝ) : physicalBesselSecondSlope L 0 = 0 := by
  have hid : (fun w : ℂ => physicalBesselClearedLocal L 0+w*physicalBesselFirstSlope L w) =
      physicalBesselClearedLocal L := by
    funext w
    have h := sub_smul_dslope (physicalBesselClearedLocal L) 0 w
    simp only [sub_zero,smul_eq_mul] at h
    change physicalBesselClearedLocal L 0+w*dslope (physicalBesselClearedLocal L) 0 w = _
    linear_combination h
  have heq : deriv (physicalBesselClearedLocal L) =ᶠ[𝓝 0]
      (fun w : ℂ => physicalBesselFirstSlope L w+w*deriv (physicalBesselFirstSlope L) w) := by
    filter_upwards [(physical_bessel_first_slope_analytic L).eventually_analyticAt] with w ha
    have hd := (hasDerivAt_const w (physicalBesselClearedLocal L 0)).add
      ((hasDerivAt_id w).mul ha.differentiableAt.hasDerivAt)
    dsimp only [id_eq] at hd
    rw [hid] at hd
    convert hd.deriv using 1
    dsimp
    ring
  have ha := physical_bessel_first_slope_analytic L
  have hd := ha.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id (0:ℂ)).mul ha.deriv.differentiableAt.hasDerivAt)
  dsimp only [id_eq] at hd
  have he := heq.deriv_eq
  rw [physical_bessel_cleared_local_second,hd.deriv] at he
  rw [physicalBesselSecondSlope,dslope_same]
  linear_combination -(1/2:ℂ)*he

/-- Actual analytic Laurent remainder, rather than a formal truncated series. -/
theorem physical_bessel_cleared_taylor_identity (L : ℝ) (w : ℂ) :
    physicalBesselClearedLocal L w = 3+(1-(L:ℂ))*w+w^3*physicalBesselLaurentFactor L w := by
  have h0 := sub_smul_dslope (physicalBesselClearedLocal L) 0 w
  have h1 := sub_smul_dslope (physicalBesselFirstSlope L) 0 w
  have h2 := sub_smul_dslope (physicalBesselSecondSlope L) 0 w
  simp only [sub_zero,smul_eq_mul] at h0 h1 h2
  change w*physicalBesselFirstSlope L w = _ at h0
  change w*physicalBesselSecondSlope L w = _ at h1
  change w*physicalBesselLaurentFactor L w = _ at h2
  rw [physical_bessel_cleared_local_zero] at h0
  rw [physical_bessel_first_slope_zero] at h1
  rw [physical_bessel_second_slope_zero] at h2
  linear_combination -h0-w*h1-w^2*h2

theorem physical_bessel_actual_laurent_remainder (L : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w : ℂ in 𝓝[≠] 0,
      ‖complexRWPotential L (physicalOriginInverse w)-3/w^4-(1-(L:ℂ))/w^3‖ ≤ B/‖w‖ := by
  let B := ‖physicalBesselLaurentFactor L 0‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalBesselLaurentFactor L w‖ < B :=
    ((physical_bessel_laurent_factor_analytic L).differentiableAt.continuousAt.norm).tendsto.eventually
      (eventually_lt_nhds (by dsimp [B]; linarith))
  refine ⟨B,hB,?_⟩
  filter_upwards [physical_bessel_actual_cleared_potential L,hb.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hb' hw0
  have hn : w ≠ 0 := by simpa using hw0
  have he : complexRWPotential L (physicalOriginInverse w)-3/w^4-(1-(L:ℂ))/w^3 =
      physicalBesselLaurentFactor L w/w := by
    have ht := physical_bessel_cleared_taylor_identity L w
    rw [←hw] at ht
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    calc
      w^4*(complexRWPotential L (physicalOriginInverse w)-3/w^4-(1-(L:ℂ))/w^3) =
          w^4*complexRWPotential L (physicalOriginInverse w)-3-(1-(L:ℂ))*w := by
        field_simp [hn]
        ring
      _ = w^3*physicalBesselLaurentFactor L w := by linear_combination ht
      _ = w^4*(physicalBesselLaurentFactor L w/w) := by field_simp [hn]; ring
  rw [he,norm_div]
  exact div_le_div_of_nonneg_right hb'.le (norm_nonneg _)

end RWZ
