import RWZ.GreenKernelClosedContinuation
import RWZ.GreenKernelRealBoundaryKernel

namespace RWZ.GreenKernel.ClosedContinuation
open Set Filter MeasureTheory Metric
open scoped Topology

theorem flux_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => complexHorizonFlux V s X) closedDomain := by
  intro s hs
  let d := ‖s‖/2
  have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hs.2)
  have hds : d < ‖s‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hs.2]
  have hnorm : ∀ᶠ v in 𝓝[closedDomain] s, d ≤ ‖v‖ :=
    (((continuous_norm.tendsto s).eventually (eventually_gt_nhds hds)).mono (fun _ h => h.le)).filter_mono
      nhdsWithin_le_nhds
  let F : ℂ → ℝ → ℂ := fun v => (Iic X).indicator
    (fun u => Complex.exp (-2*v*(X-u:ℝ))*complexHorizonDensity V v u)
  let A := Real.exp (potentialMass V/d)
  have hm : ∀ᶠ v in 𝓝[closedDomain] s, AEStronglyMeasurable (F v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hq := Volt.density_integrable hv.1 hv.2 hV hVc
    have he : Continuous (fun u : ℝ => Complex.exp (-2*v*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hb : ∀ᶠ v in 𝓝[closedDomain] s, ∀ᵐ u, ‖F v u‖ ≤ A*|V u| := by
    filter_upwards [hnorm,self_mem_nhdsWithin] with v hvn hv
    apply Eventually.of_forall
    intro u
    have hc := Volt.Hol.envelope_compact_bound hV hVc hv.1 hv.2 hd hvn u
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,norm_mul]
      calc
        _ ≤ ‖complexHorizonDensity V v u‖ := mul_le_of_le_one_left (norm_nonneg _)
          (complex_horizon_damping_bound hv.1 (sub_nonneg.mpr hu))
        _ ≤ A*|V u| := by
          dsimp [complexHorizonDensity]
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    · rw [indicator_of_not_mem hu,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hc : ∀ᵐ u, ContinuousWithinAt (fun v => F v u) closedDomain s := by
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ Iic X
    · simp only [F,indicator_of_mem hu,complexHorizonDensity]
      exact (by fun_prop : Continuous
        (fun v : ℂ => Complex.exp (-2*v*(X-u:ℝ)))).continuousWithinAt.mul
        (continuousWithinAt_const.mul (envelope_closed_continuous hV hVc u s hs))
    · simp only [F,indicator_of_not_mem hu]
      exact continuousWithinAt_const
  have he : (fun v => ∫ u, F v u) = fun v => complexHorizonFlux V v X := by
    funext v
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,complex_horizon_flux_integral]
  rw [←he]
  exact continuousWithinAt_of_dominated hm hb (hV.abs.const_mul A) hc

theorem inprime_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => complexHorizonINprime V s X) closedDomain :=
  (by fun_prop : ContinuousOn (fun s : ℂ => Complex.exp (s*(X:ℂ))) _).mul
    ((continuousOn_id.mul (envelope_closed_continuous hV hVc X)).add
      (flux_closed_continuous hV hVc X))

theorem derivative_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => deriv (complexHorizonIN V s) X) closedDomain := by
  apply (inprime_closed_continuous hV hVc X).congr
  intro s hs
  exact (Volt.in_derivative hs.1 hs.2 hV hVc X).deriv

theorem full_state_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn
      (fun s => (complexHorizonIN V s X,deriv (complexHorizonIN V s) X)) closedDomain :=
  (in_closed_continuous hV hVc X).prodMk (derivative_closed_continuous hV hVc X)

theorem up_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => complexHorizonIN (reflectedPotential V) s (-X)) closedDomain :=
  in_closed_continuous (reflectedPotential_integrable hV) (hVc.comp continuous_neg) (-X)

theorem up_derivative_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn
      (fun s => deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X) closedDomain := by
  apply ((derivative_closed_continuous (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (-X)).neg).congr
  intro s hs
  exact RealBoundary.up_derivative hs.1 hs.2 hV hVc X

theorem up_full_state_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s =>
      (complexHorizonIN (reflectedPotential V) s (-X),
        deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X)) closedDomain :=
  (up_closed_continuous hV hVc X).prodMk (up_derivative_closed_continuous hV hVc X)

theorem wronskian_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : ContinuousOn (fun s => RWZ.wronskian
      (complexHorizonIN V s X) (deriv (complexHorizonIN V s) X)
      (complexHorizonIN (reflectedPotential V) s (-X))
      (deriv (fun Y => complexHorizonIN (reflectedPotential V) s (-Y)) X)) closedDomain :=
  ((in_closed_continuous hV hVc X).mul (up_derivative_closed_continuous hV hVc X)).sub
    ((up_closed_continuous hV hVc X).mul (derivative_closed_continuous hV hVc X))

end RWZ.GreenKernel.ClosedContinuation

#print axioms RWZ.GreenKernel.ClosedContinuation.flux_closed_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.full_state_closed_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.wronskian_closed_continuous
