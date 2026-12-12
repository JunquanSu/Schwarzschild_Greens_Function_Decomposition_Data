import RWZ.HorizonCriticalOuterLegsGeometry
import RWZ.ExteriorMatchingEndpointVariation

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Finite two-row free-mode estimate. The state bound is derived from
the actual ODE and partial mass, rather than assumed as a seed estimate. -/
theorem horizon_critical_outer_leg_unit_variation
    {k : ℂ} {w q p : ℝ → ℂ} {a B D T : ℝ}
    (hw : Continuous w)
    (hq : ∀ t, HasDerivAt q (k*p t) t)
    (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t)
    (hq0 : q 0=1) (hp0 : p 0=1)
    (ha : 0 ≤ a)
    (hk : |k.re| ≤ a) (hT : 0 ≤ T) (hTB : T ≤ B)
    (hmass : ∀ u ∈ Icc 0 T, (∫ t in (0:ℝ)..u, ‖w t‖) ≤ D) :
    let M := 2*Real.exp (2*a*B+D)+1
    let C := (1+Real.exp (2*a*B))*(Real.exp (a*B)*M/2)
    ‖q T/Complex.exp (k*(T:ℂ))-1‖ ≤ C*(∫ t in (0:ℝ)..T, ‖w t‖) ∧
    ‖p T/Complex.exp (k*(T:ℂ))-1‖ ≤ C*(∫ t in (0:ℝ)..T, ‖w t‖) := by
  let M := 2*Real.exp (2*a*B+D)+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hqM (u : ℝ) (hu : u ∈ Icc 0 T) : ‖q u‖ ≤ M := by
    have he := horizon_monodromy_energy_growth k hw hq hp u hu.1
    simp only [hq0,hp0,horizon_lower_energy_norms,norm_one,one_pow,one_add_one_eq_two] at he
    have harg : 2*|k.re| * u+(∫ t in (0:ℝ)..u, ‖w t‖) ≤ 2*a*B+D := by
      have hm := mul_le_mul hk (hu.2.trans hTB) hu.1 ha
      linarith [hmass u hu]
    have he' := he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num))
    dsimp [M]
    nlinarith [sq_nonneg (‖q u‖-1),sq_nonneg ‖p u‖]
  have he := ExteriorMatchingEndpoint.reciprocal_mode_error
    (by norm_num : (1:ℂ) ≠ 0) hw hq hp ha hM zero_le_one le_rfl hk hT hTB
    hqM (by norm_num : ‖(1:ℂ)⁻¹‖ ≤ 1)
    (by simp [hq0] : ‖q 0/(1:ℂ)-1‖ ≤ (0:ℝ))
    (by simp [hp0] : ‖p 0/(1:ℂ)-1‖ ≤ (0:ℝ))
  simpa only [M,mul_one,one_mul,zero_add,mul_assoc] using he

end RWZ
