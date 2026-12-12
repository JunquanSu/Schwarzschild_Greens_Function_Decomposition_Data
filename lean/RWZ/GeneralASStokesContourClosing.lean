import RWZ.GeneralASStokesContourDensityBound

namespace RWZ
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 2200000

noncomputable def gascCircleDensity (ell:ℕ) (t θ:ℝ) : ℂ :=
  deriv (circleMap 0 (strengthContourRadius t)) θ*
    gascDensity ell (circleMap 0 (strengthContourRadius t) θ)
noncomputable def gascClosing (ell:ℕ) (t:ℝ) : ℂ :=
  ∫ θ in (strengthContourAngle t)..(2*Real.pi-strengthContourAngle t), gascCircleDensity ell t θ

theorem gasc_closing_bound (ell:ℕ) (hell:2≤ell) :
    ∃ C:ℝ, 0<C ∧ ∀t:ℝ, 0≤t →
      ‖gascClosing ell t‖≤C*(1+bankDerivativeHeight+t)^(removableASIndex ell+1)*Real.exp ((removableASIndex ell:ℝ)-t) := by
  obtain ⟨C,hC,hD⟩ := gasc_density_large_bound ell hell
  refine ⟨2*Real.pi*C*3^(removableASIndex ell+1),by positivity,?_⟩
  intro t ht
  have hR := strength_contour_radius_large ht
  have hθ := strength_contour_angle_range ht
  have hL : strengthContourAngle t≤2*Real.pi-strengthContourAngle t := by linarith
  have hpoint (u:ℝ) : ‖circleMap 0 (strengthContourRadius t) u‖=strengthContourRadius t := by
    rw [norm_circleMap_zero,abs_of_pos (by linarith : 0<strengthContourRadius t)]
  have hd (u:ℝ) (hu:u∈Icc (strengthContourAngle t) (2*Real.pi-strengthContourAngle t)) :
      ‖gascCircleDensity ell t u‖≤C*(strengthContourRadius t)^(removableASIndex ell+1)*Real.exp ((removableASIndex ell:ℝ)-t) := by
    have hh := hD (circleMap 0 (strengthContourRadius t) u) (by rw [hpoint]; exact hR.le)
    rw [hpoint] at hh
    have hN : (8:ℝ)≤(removableASIndex ell:ℝ) := by
      rw [removable_as_index_frequency ell]
      nlinarith [gasc_gamma_ge_four ell hell]
    have hExp : Real.exp ((removableASIndex ell:ℝ)*(circleMap 0 (strengthContourRadius t) u).re)≤Real.exp ((removableASIndex ell:ℝ)-t) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (strength_contour_left_arc_re ht hu)
        (by positivity : (0:ℝ)≤(removableASIndex ell:ℝ))
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) ht]
    have hder : ‖deriv (circleMap 0 (strengthContourRadius t)) u‖=strengthContourRadius t := by
      rw [deriv_circleMap,norm_mul,norm_I,mul_one,hpoint]
    rw [gascCircleDensity,norm_mul,hder]
    calc
      _ ≤ strengthContourRadius t*(C*strengthContourRadius t^(removableASIndex ell)*Real.exp ((removableASIndex ell:ℝ)-t)) :=
        mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left hExp (by positivity))) (by linarith)
      _ = _ := by rw [pow_succ]; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u hu => hd u (by rw [uIoc_of_le hL] at hu; exact ⟨hu.1.le,hu.2⟩))
  change ‖gascClosing ell t‖≤_ at hi
  have hlen : |(2*Real.pi-strengthContourAngle t)-strengthContourAngle t|≤2*Real.pi := by
    rw [abs_of_nonneg (sub_nonneg.mpr hL)]
    linarith [hθ.1]
  have hrad := strength_contour_rho_norm_upper (Or.inl rfl) ht
  change strengthContourRadius t≤3*(1+bankDerivativeHeight+t) at hrad
  have hp := pow_le_pow_left₀ (by dsimp [strengthContourRadius]; positivity) hrad (removableASIndex ell+1)
  calc
    _ ≤ (C*strengthContourRadius t^(removableASIndex ell+1)*Real.exp ((removableASIndex ell:ℝ)-t))*(2*Real.pi) :=
      hi.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ ≤ (C*(3*(1+bankDerivativeHeight+t))^(removableASIndex ell+1)*Real.exp ((removableASIndex ell:ℝ)-t))*(2*Real.pi) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The actual left closing arc contributes zero in the limit. This
proves the infinity part of the contour deformation on the physical rho
images; it is not a chosen endpoint condition. -/
theorem gasc_closing_atTop (ell:ℕ) (hell:2≤ell) : Tendsto (gascClosing ell) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := gasc_closing_bound ell hell
  let c := 1+bankDerivativeHeight
  have hs : Tendsto (fun t:ℝ => c+t) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b-c)] with t ht
    linarith
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (removableASIndex ell+1)).comp hs
  have ht : Tendsto (fun t:ℝ => C*(1+bankDerivativeHeight+t)^(removableASIndex ell+1)*Real.exp ((removableASIndex ell:ℝ)-t)) atTop (𝓝 0) := by
    have hmul := hh.const_mul (C*Real.exp ((removableASIndex ell:ℝ)+c))
    simp only [mul_zero] at hmul
    convert hmul using 1
    funext t
    have he : Real.exp ((removableASIndex ell:ℝ)-t)=Real.exp ((removableASIndex ell:ℝ)+c)*Real.exp (-(c+t)) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [he]
    dsimp [c]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => hb t ht)) ht

end RWZ
