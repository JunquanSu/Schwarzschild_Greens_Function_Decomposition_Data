import RWZ.ExteriorCriticalReturnMass
import RWZ.ExteriorMatchingEndpointTransferReady

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def returnTime (B δ t : ℝ) : ℝ := B-Real.pi+δ+t
noncomputable def returnPoint (h δ t : ℝ) : ℂ :=
  exteriorCriticalTailPoint h (Real.pi-δ-t)
noncomputable def returnState (ell : ℕ) (a R B : ℝ) (s : ℂ) (δ t : ℝ) : RadialState :=
  ((actualState ell a R B s (returnTime B δ t)).1,
    -(actualState ell a R B s (returnTime B δ t)).2)
noncomputable def returnK (s : ℂ) : ℂ := -Complex.I*s
noncomputable def returnWeight (ell : ℕ) (h δ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  -Complex.I*exteriorPotential .axial ell (returnPoint h δ t)/s

theorem return_point_dictionary (h B δ t : ℝ) :
    ExteriorCollar.descentPoint h B 1 (returnTime B δ t) = returnPoint h δ t := by
  unfold ExteriorCollar.descentPoint ExteriorCollar.base ExteriorJost.speed
    returnTime returnPoint exteriorCriticalTailPoint
  push_cast
  ring

theorem return_time_derivative (B δ t : ℝ) : HasDerivAt (returnTime B δ) 1 t := by
  simpa only [returnTime] using (hasDerivAt_id t).const_add (B-Real.pi+δ)

theorem return_weight_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (δ : ℝ) (s : ℂ) : Continuous (returnWeight ell h δ s) := by
  have hc := exterior_critical_return_density_continuous ell hell hh
  have hpot : Continuous (fun t : ℝ => exteriorPotential .axial ell (returnPoint h δ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hp : returnPoint h δ t ∈ exteriorAnalyticDomain := by
      left
      change 0 < (returnPoint h δ t).re
      simpa only [returnPoint,exterior_critical_tail_point_re] using hh
    exact (exterior_potential_analytic .axial ell hell _ hp).continuousAt.comp
      (by unfold returnPoint exteriorCriticalTailPoint; fun_prop)
  exact (continuous_const.mul hpot).div_const s

/-- The SAME actual descent family, with second row U_X/s. No new solution
is selected by a matching premise or by the terminal Wronskian. -/
theorem return_actual_rows (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ)
    {R : ℝ} (hR : 0 < R) (s : ℂ) (δ t : ℝ) :
    HasDerivAt (fun u => (returnState ell a R B s δ u).1)
      (returnK s*(returnState ell a R B s δ t).2) t ∧
    HasDerivAt (fun u => (returnState ell a R B s δ u).2)
      (returnK s*(returnState ell a R B s δ t).1+
       returnWeight ell (1/R) δ s t*(returnState ell a R B s δ t).1) t := by
  have hr := actual_state_rows ell hell a B hR s (returnTime B δ t)
  have hq := hr.1.scomp t (return_time_derivative B δ t)
  have hp := (hr.2.scomp t (return_time_derivative B δ t)).neg
  constructor
  · convert hq using 1
    simp only [returnState,returnK,ExteriorCollar.descentK,ExteriorJost.speed,
      Complex.ofReal_one,one_mul,one_smul]
    ring
  · convert hp using 1
    simp only [returnState,returnK,returnWeight,ExteriorCollar.descentK,
      ExteriorCollar.descentWeight,ExteriorCollar.descentPotential,ExteriorJost.speed,
      Complex.ofReal_one,one_mul,one_smul]
    rw [return_point_dictionary]
    ring

theorem return_endpoint_dictionary (ell : ℕ) (a R B : ℝ) (s : ℂ) (δ : ℝ) :
    returnState ell a R B s δ (Real.pi-δ) =
      ((ExteriorCollar.collarFamily .axial ell a R B 1 s).1,
       -(ExteriorCollar.collarFamily .axial ell a R B 1 s).2) := by
  have ht : returnTime B δ (Real.pi-δ) = B := by unfold returnTime; ring
  simp only [returnState,ht,actualState,ExteriorCollar.collarFamily]

theorem return_weight_actual_integral (ell : ℕ) (hell : 2 ≤ ell)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (s : ℂ) :
    (∫ t in (0:ℝ)..(Real.pi-δ), ‖returnWeight ell h δ s t‖) ≤
      exteriorCriticalReturnConstant ell/(‖s‖*δ) := by
  have hb := (exterior_critical_return_actual_integral ell hell hh hδ hδπ).2
  calc
    _ = (∫ t in (0:ℝ)..(Real.pi-δ), exteriorCriticalReturnDensity ell h ((Real.pi-δ)-t))/‖s‖ := by
      simp only [returnWeight,returnPoint,exteriorCriticalReturnDensity,
        norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul]
      rw [intervalIntegral.integral_div]
    _ = (∫ y in (0:ℝ)..(Real.pi-δ), exteriorCriticalReturnDensity ell h y)/‖s‖ := by
      rw [intervalIntegral.integral_comp_sub_left]
      congr 2 <;> ring
    _ ≤ (exteriorCriticalReturnConstant ell/δ)/‖s‖ :=
      div_le_div_of_nonneg_right hb (norm_nonneg s)
    _ = _ := by ring

end RWZ.ExteriorCriticalReturn
