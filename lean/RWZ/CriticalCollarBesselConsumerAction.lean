import RWZ.CriticalCollarBesselConsumer

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Apply the actual operator estimate to ANY initial Bessel-coordinate
vector. A prescribed physical state must first be multiplied by the exact
initial frame inverse; Confucius's actual IVP consumer supplies that step. -/
theorem critical_collar_bessel_actual_action_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ (R : ℝ), R0≤R →
      ∀ (s : ℂ), ‖s+(R:ℂ)‖≤a → ∀ t ∈ Icc (-sqrt R) (sqrt R),
        ∀ v : BesselFramePerturbationState,
          ‖besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t v-
            besselFramePerturbationFrame (criticalCollarScaled s R t) v‖≤C/sqrt R*‖v‖ := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := critical_collar_bessel_actual_error ell hell ha
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs t ht v
  have he := hb R hR s hs t ht
  exact (((besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t-
    besselFramePerturbationFrame (criticalCollarScaled s R t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg v)))

theorem critical_collar_bessel_actual_initial (ell : ℕ) (s : ℂ) (R : ℝ) :
    besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) (-sqrt R)=
      besselFramePerturbationFrame (criticalCollarScaled s R (-sqrt R)) := by
  rw [critical_collar_bessel_coordinate]
  exact bessel_affine_frame_disk_initial _ _ _

theorem critical_collar_bessel_control_exact_rate (ell : ℕ) :
    besselAffineFrameRate (sqrt 2*criticalBesselConstant ell/4)=criticalCollarBesselRate ell/4 := by
  unfold criticalCollarBesselRate besselAffineFrameRate
  ring

theorem critical_collar_bessel_control_missing_scale : (1/Real.sqrt 16:ℝ)≠1/16 := by
  have hs : Real.sqrt (16:ℝ)=4 := by
    rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
    norm_num
  rw [hs]
  norm_num

end RWZ
