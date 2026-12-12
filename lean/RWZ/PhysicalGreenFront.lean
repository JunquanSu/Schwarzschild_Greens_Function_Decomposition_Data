import RWZ.PhysicalGreenArcs

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Actual Born tail after subtracting its free term, with the extra
frequency power needed at the exact causal front. -/
theorem born_remainder_bound {k : ℂ} {V : ℝ → ℝ} (hk : 0 ≤ k.im)
    (hV : Integrable V) (hsmall : potentialMass V < 2*‖k‖) (x y : ℝ) :
    ‖(∑' n, bornTerm V k y n x)-freeKernel k x y‖ ≤
      Real.exp (-k.im*|x-y|)*potentialMass V/(2*‖k‖*(2*‖k‖-potentialMass V)) := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun t => abs_nonneg _)
  have hR : 0 < 2*‖k‖ := hQ.trans_lt hsmall
  let r := potentialMass V/(2*‖k‖)
  let E := Real.exp (-k.im*|x-y|)/(2*‖k‖)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hR).mpr hsmall
  have hsum : HasSum (fun n : ℕ => (E*r)*r^n) ((E*r)*(1-r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (E*r)
  have hb (n : ℕ) : ‖bornTerm V k y (n+1) x‖ ≤ (E*r)*r^n := by
    apply ((born_term_control y hk hV (n+1)).2 x).trans_eq
    dsimp [E,r]
    rw [pow_succ]
    ring
  have hsplit := (born_series_bound x y hk hV hsmall).1.tsum_eq_zero_add
  simp only [bornTerm] at hsplit
  rw [hsplit,add_sub_cancel_left]
  apply (tsum_of_norm_bounded hsum hb).trans_eq
  dsimp [E,r]
  have hd : 2*‖k‖-potentialMass V ≠ 0 := by linarith
  field_simp
  <;> ring

/-- The exact free density at the front, in the source Wronskian and
counterclockwise upper-contour convention. -/
theorem free_green_front_density {k : ℂ} (hk : k ≠ 0) (x y : ℝ) :
    Complex.exp (-Complex.I*k*|x-y|)*freeKernel k x y*(Complex.I*k) = (1/2:ℂ) := by
  unfold freeKernel
  rw [show -Complex.I*k*|x-y| = -(Complex.I*k*|x-y|) by ring,Complex.exp_neg]
  field_simp [hk,Complex.exp_ne_zero,Complex.I_ne_zero]
  <;> ring

/-- At the equality front the complete nonzero-potential density differs
from 1/2 by O(1/R), uniformly in the contour angle. -/
theorem upper_born_front_density_bound {V : ℝ → ℝ} (hV : Integrable V) {R : ℝ}
    (hR : 0 < R) (hQ : potentialMass V ≤ R) (x y θ : ℝ) :
    ‖upperBornDensity V R |x-y| x y θ-(1/2:ℂ)‖ ≤
      potentialMass V/(2*(2*R-potentialMass V)) := by
  let k := clippedCircle R θ
  have hk : 0 ≤ k.im := clipped_circle_im_nonneg hR.le θ
  have hn : ‖k‖ = R := (upper_circle_norm R (clippedAngle θ)).trans (abs_of_pos hR)
  have hk0 : k ≠ 0 := norm_pos_iff.mp (by rwa [hn])
  have hs : potentialMass V < 2*‖k‖ := by rw [hn]; linarith
  have hb := born_remainder_bound hk hV hs x y
  rw [hn] at hb
  have he : upperBornDensity V R |x-y| x y θ-(1/2:ℂ) =
      Complex.exp (-Complex.I*k*|x-y|)*
        ((∑' n, bornTerm V k y n x)-freeKernel k x y)*(Complex.I*k) := by
    rw [←free_green_front_density hk0 x y]
    unfold upperBornDensity
    change Complex.exp (-Complex.I*k*|x-y|)*(∑' n, bornTerm V k y n x)*(Complex.I*k)-
      Complex.exp (-Complex.I*k*|x-y|)*freeKernel k x y*(Complex.I*k) = _
    ring
  rw [he,norm_mul,norm_mul,fourier_norm]
  simp only [norm_mul,Complex.norm_I,one_mul,hn]
  calc
    _ ≤ Real.exp (k.im*|x-y|)*
        (Real.exp (-k.im*|x-y|)*potentialMass V/(2*R*(2*R-potentialMass V)))*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hR.le
    _ = (Real.exp (k.im*|x-y|)*Real.exp (-k.im*|x-y|))*
        potentialMass V/(2*(2*R-potentialMass V)) := by
      have hd : 2*R-potentialMass V ≠ 0 := by linarith
      field_simp
      <;> ring
    _ = _ := by
      rw [show -k.im*|x-y| = -(k.im*|x-y|) by ring,Real.exp_neg,
        mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]

/-- Quantitative equality-front error for the ACTUAL unit Jost quotient. -/
theorem upper_jost_front_arc_error {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (x y : ℝ) :
    ‖(∫ θ in (0:ℝ)..π, upperJostDensity hV hVc R |x-y| x y θ)-(π/2:ℂ)‖ ≤
      (potentialMass V/(2*(2*R-potentialMass V)))*π := by
  have hi := upper_jost_density_intervalIntegrable hV hVc hR hQ |x-y| x y le_rfl
  have he : (∫ θ in (0:ℝ)..π, (1/2:ℂ)) = (π/2:ℂ) := by simp; ring
  have hbound : ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 π),
      ‖upperJostDensity hV hVc R |x-y| x y θ-(1/2:ℂ)‖ ≤
        potentialMass V/(2*(2*R-potentialMass V)) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [upper_jost_density_ae_eq_born hV hVc hR hQ |x-y| x y] with θ hθ
    intro ht
    rw [hθ ht]
    exact upper_born_front_density_bound hV hR hQ.le x y θ
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp hbound)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,he] at hb
  simpa only [sub_zero,abs_of_pos pi_pos] using hb

/-- Exact equality-front limit for the genuine normalized Jost quotient of
ANY continuous L1 potential. The perturbation is controlled, not discarded. -/
theorem upper_jost_front_arc_limit {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (x y : ℝ) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, upperJostDensity hV hVc R |x-y| x y θ)
      atTop (𝓝 (π/2:ℂ)) := by
  have htwo : (0:ℝ) < 2 := by norm_num
  have hinner : Tendsto (fun R : ℝ => 2*R-potentialMass V) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-potentialMass V) (tendsto_id.const_mul_atTop htwo)
  have hden : Tendsto (fun R : ℝ => 2*(2*R-potentialMass V)) atTop atTop :=
    hinner.const_mul_atTop htwo
  have hlim := (hden.const_div_atTop (potentialMass V)).mul_const π
  simp only [zero_mul] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply _root_.squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_gt_atTop (max 0 (potentialMass V))] with R hR
  exact upper_jost_front_arc_error hV hVc
    (lt_of_le_of_lt (le_max_left _ _) hR) (lt_of_le_of_lt (le_max_right _ _) hR) x y

theorem physical_jost_upper_front_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π,
      upperJostDensity (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 R |x-y| x y θ)
      atTop (𝓝 (π/2:ℂ)) :=
  upper_jost_front_arc_limit _ _ x y

/-- A physical, nonzero-potential negative control for replacing the strict
upper-arc time inequality with its equality case. -/
theorem physical_jost_upper_front_not_vanish (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x y : ℝ) :
    ¬Tendsto (fun R => ∫ θ in (0:ℝ)..π,
      upperJostDensity (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 R |x-y| x y θ) atTop (𝓝 (0:ℂ)) := by
  intro hz
  have he := tendsto_nhds_unique (physical_jost_upper_front_limit p ell hell x y) hz
  have hp : (π/2:ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast pi_ne_zero) (by norm_num)
  exact hp he

end RWZ
