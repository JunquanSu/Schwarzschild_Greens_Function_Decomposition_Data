import RWZ.NegativeRadialContinuation
import RWZ.LowFrequencyAmplitudeLateralUnit
import RWZ.ExteriorInverseCoordinates

namespace RWZ.NegativeRadialBank
open Set Filter Complex
open scoped Topology

noncomputable def rayRho (A σ t : ℝ) : ℂ := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)

theorem ray_domain {A : ℝ} (hA : 0<A) (σ t : ℝ) :
    exteriorRayPoint A 0 σ t∈exteriorAnalyticDomain :=
  Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)

theorem ray_inverse {A : ℝ} (hA : 0<A) (σ t : ℝ) :
    rayRho A σ t-1∈Complex.slitPlane ∧ exteriorComplexTortoise (rayRho A σ t)=exteriorRayPoint A 0 σ t :=
  exterior_analytic_inverse _ (ray_domain hA σ t)

theorem ray_real_identity {A : ℝ} (hA : 0<A) (σ t : ℝ) :
    (rayRho A σ t).re=A-Real.log ‖rayRho A σ t-1‖ := by
  have h := congrArg Complex.re (ray_inverse hA σ t).2
  rw [exterior_tortoise_re,exterior_ray_re] at h
  linarith

theorem ray_norm_sub_one_atTop {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ=>‖rayRho A σ t-1‖) atTop atTop := by
  have ht := tendsto_atTop_add_const_right atTop (-1:ℝ)
    (low_frequency_amplitude_actual_ray_rho_norm hA hσ)
  apply tendsto_atTop_mono _ ht
  intro t
  simpa only [rayRho,norm_one,sub_eq_add_neg] using norm_sub_norm_le (rayRho A σ t) (1:ℂ)

theorem actual_ray_rho_re_atBot {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ=>(rayRho A σ t).re) atTop atBot := by
  have hl := Real.tendsto_log_atTop.comp (ray_norm_sub_one_atTop hA hσ)
  have h := tendsto_atBot_add_const_right atTop A (tendsto_neg_atTop_atBot.comp hl)
  apply h.congr'
  exact Eventually.of_forall (fun t=>by
    change -Real.log ‖rayRho A σ t-1‖+A=(rayRho A σ t).re
    rw [ray_real_identity hA]
    ring)

theorem tortoise_negative_im {r : ℂ} (hr : (exteriorComplexTortoise r).im<0) : r.im<0 := by
  by_contra h
  have hi : 0≤r.im := le_of_not_gt h
  have ha : 0≤Complex.arg (r-1) := Complex.arg_nonneg_iff.mpr (by simpa using hi)
  rw [exterior_tortoise_im] at hr
  linarith

theorem actual_ray_rho_im_sign {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) :
    0<σ*(rayRho A σ t).im := by
  have hi := ray_inverse hA σ t
  rcases hσ with rfl|rfl
  · have h := exterior_tortoise_positive_im hi.1 (by rw [hi.2,exterior_ray_im];linarith)
    simpa using h
  · have h := tortoise_negative_im (r:=rayRho A (-1) t) (by rw [hi.2,exterior_ray_im];linarith)
    simpa using h

end RWZ.NegativeRadialBank
