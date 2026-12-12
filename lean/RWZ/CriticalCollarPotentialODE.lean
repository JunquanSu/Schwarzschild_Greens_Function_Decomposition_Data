import RWZ.CriticalCollarPotentialRadius
import RWZ.ExteriorJostSpaceODE

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem critical_collar_point_derivative (R t : ℝ) :
    HasDerivAt (criticalCollarPoint R) (-Complex.I/(R:ℂ)) t := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul Complex.I).const_sub 1).div_const (R:ℂ)
  change HasDerivAt (fun u : ℝ => criticalExteriorDomainPoint+
    (1-Complex.I*(u:ℂ))/(R:ℂ)) _ t
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,neg_div]
    using h.const_add criticalExteriorDomainPoint

theorem critical_collar_scaled_derivative (s : ℂ) (R t : ℝ) :
    HasDerivAt (criticalCollarScaled s R) (-Complex.I*s/(R:ℂ)) t := by
  have h := (((((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul Complex.I).const_sub 1).div_const (R:ℂ)).const_mul s)
  convert h using 1
  simp only [criticalCollarScaled,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one]
  ring

theorem critical_collar_coefficient_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) :
    Continuous (criticalCollarCoefficient ell s R) := by
  have hpot : Continuous (fun t : ℝ => exteriorPotential .axial ell (criticalCollarPoint R t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hp : criticalCollarPoint R t ∈ exteriorAnalyticDomain :=
      Or.inl (critical_collar_point_right hR t)
    exact ContinuousAt.comp (f:=criticalCollarPoint R)
      (exterior_potential_analytic .axial ell hell _ hp).continuousAt
      (critical_collar_point_derivative R t).continuousAt
  have hz : Continuous (criticalCollarScaled s R) :=
    continuous_iff_continuousAt.mpr (fun t => (critical_collar_scaled_derivative s R t).continuousAt)
  exact (hpot.div_const (s^2)).sub (continuous_const.div
    (continuous_const.mul (hz.pow 2))
    (fun t => mul_ne_zero (by norm_num) (pow_ne_zero 2 (critical_collar_scaled_ne_zero hs hR.ne' t))))

/-- Exact coefficient identity in the scaled physical equation. -/
theorem critical_collar_scaled_ode_coefficient (ell : ℕ) {s : ℂ} (hs : s ≠ 0)
    (R t : ℝ) :
    1+3/(4*(criticalCollarScaled s R t)^2)+criticalCollarCoefficient ell s R t =
      (s^2+exteriorPotential .axial ell (criticalCollarPoint R t))/s^2 := by
  unfold criticalCollarCoefficient
  field_simp
  ring

noncomputable def criticalCollarUPState (ell : ℕ) (σ : ℝ) (s : ℂ) (R t : ℝ) : ℂ × ℂ :=
  (ExteriorJost.spatialJost .axial ell σ s (criticalCollarPoint R t),
    deriv (ExteriorJost.spatialJost .axial ell σ s) (criticalCollarPoint R t)/s)

/-- BOTH actual spatial Jost rows obey the comparison-plus-actual-error ODE
on this physical path. The second row is d/dz, not d/dt. -/
theorem critical_collar_actual_UP_ode (ell : ℕ) (hell : 2 ≤ ell)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (hd : 0 ≤ (ExteriorJost.damping s σ).re) (t : ℝ) :
    HasDerivAt (criticalCollarUPState ell σ s R)
      ((-Complex.I*s/(R:ℂ))*(criticalCollarUPState ell σ s R t).2,
       (-Complex.I*s/(R:ℂ)) *
         (1+3/(4*(criticalCollarScaled s R t)^2)+criticalCollarCoefficient ell s R t) *
         (criticalCollarUPState ell σ s R t).1) t := by
  have hp := critical_collar_point_right hR t
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hv := ((ExteriorJost.spatial_jost_holomorphic .axial ell hell hσ hs hd _ hp).differentiableAt.hasDerivAt).scomp t (critical_collar_point_derivative R t)
  have hdv := ((ExteriorJost.spatial_jost_ode .axial ell hell hp hσ hs hd).scomp t (critical_collar_point_derivative R t)).div_const s
  apply (hv.prodMk hdv).congr_deriv
  rw [critical_collar_scaled_ode_coefficient ell hs R t]
  apply Prod.ext
  · simp only [criticalCollarUPState,smul_eq_mul,Prod.fst,Prod.snd]
    field_simp [hs,hRc]
    ring
  · simp only [criticalCollarUPState,smul_eq_mul,Prod.fst,Prod.snd]
    field_simp [hs,hRc]
    ring

end RWZ
