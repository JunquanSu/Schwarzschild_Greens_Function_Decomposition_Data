import RWZ.LowFrequencyBranchFirstSpatialForcingInfinity

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- Literal finite first-forcing identity, with the genuine common
spatial primitive and the actual principal logarithm. -/
theorem actual_finite_first_forcing_spatial (ell : ℕ) (hell : 2≤ell)
    {A σ t B : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) (htB : t≤B) :
    (∫ u in t..B,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)=
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))-
          Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))+
            regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
              (exteriorRayPoint A 0 σ B)-
            regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
              (exteriorRayPoint A 0 σ t) := by
  let a := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let Z := fun u : ℝ => exteriorRayPoint A 0 σ u
  let g := fun u : ℝ => speed σ*firstForcing ell a (Z u)
  let P := fun u : ℝ => regularForcingPrimitive ell a (Z u)+Complex.log (exteriorAnalyticRho (Z u))
  have hZ (u : ℝ) : 0<(Z u).re := by
    simpa only [Z,exterior_ray_re,zero_mul,add_zero] using hA
  have hcoord : Continuous Z := by dsimp [Z,exteriorRayPoint];fun_prop
  have hg : Continuous g := continuous_const.mul (continuous_iff_continuousAt.mpr (fun u =>
    (actual_first_forcing_analytic ell hell a (Z u) (hZ u)).continuousAt.comp (f:=Z) hcoord.continuousAt))
  have hd (u : ℝ) : HasDerivAt P (g u) u := by
    have hp := low_frequency_amplitude_vertical_comp_derivative A σ u
      (actual_regular_forcing_primitive_derivative ell hell a (hZ u))
    have hl := actual_log_rho_ray_derivative (σ:=σ) hA u
    apply (hp.add hl).congr_deriv
    dsimp [g,regularForcing,Z]
    ring
  have he : (∫ u in t..B,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)=∫ u in t..B,g u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    exact actual_first_forcing_spatial_dictionary ell hell hA hσ t u hu.1 (ht.trans hu.1)
  rw [he]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hg.intervalIntegrable t B)
  convert hi using 1
  dsimp [P,a,Z]
  ring

/-- The SAME actual finite first forcing has a derived finite part on
both rays. This remains a zero-frequency finite-forcing result; the
nonzero-frequency renormalized difference still needs its own proof. -/
theorem actual_first_forcing_finite_part_limit (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    Tendsto (fun B : ℝ => (∫ u in t..B,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))) atTop
      (𝓝 (firstForcingInfinity ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))-
        (regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
          (exteriorRayPoint A 0 σ t)+Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))))) := by
  have hh := (actual_regular_primitive_ray_limit ell hell
    (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) hA hσ).sub_const
      (regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ t)+Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop t] with B hB
  rw [actual_finite_first_forcing_spatial ell hell hA hσ ht hB]
  ring

noncomputable def firstForcingFinitePart (ell : ℕ) (A : ℝ) : ℂ :=
  firstForcingInfinity ell (exteriorAnalyticRho (A:ℂ))-
    (regularForcingPrimitive ell (exteriorAnalyticRho (A:ℂ)) (A:ℂ)+Complex.log (exteriorAnalyticRho (A:ℂ)))

/-- At the real anchor the finite part is one common constant for the
two actual rays. Its equality is derived, not a physical matching premise. -/
theorem actual_both_ray_first_finite_part (ell : ℕ) (hell : 2≤ell)
    {A : ℝ} (hA : 0<A) : ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      Tendsto (fun B : ℝ => (∫ u in (0:ℝ)..B,deriv (fun s : ℂ => Near.interaction ell s A σ 0 u) 0*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
          Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))) atTop
        (𝓝 (firstForcingFinitePart ell A)) := by
  intro σ hσ
  have hh := actual_first_forcing_finite_part_limit ell hell hA hσ (show (0:ℝ)≤0 by norm_num)
  simpa only [firstForcingFinitePart,exteriorRayPoint,zero_mul,mul_zero,add_zero,
    Complex.ofReal_zero] using hh

end RWZ.LowFrequencyBranchFirst.SpatialForcing
