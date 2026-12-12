import RWZ.RightPIAStrengthBounds

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

theorem first_eq_outgoing (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ X : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hX : 0 < X) :
    first p ell σ s X = outgoingPrime p ell X σ s 0 := by
  have he := (spatial_jost_derivative_ray p ell hell hX hσ hs hd 0).deriv
  have hx : exteriorRayPoint X 0 σ 0 = (X:ℂ) := by simp [exteriorRayPoint]
  simpa only [hx,first] using he

theorem pia_real_parameter_maps (σ : ℝ) (sgn : ℝ) (hsgn : sgn ≠ 0) :
    MapsTo (fun ν : ℝ => (sgn:ℂ)*(ν:ℂ)) (Ioi 0) (closedRayDamping σ) := by
  intro ν hν
  have hd : (damping ((sgn:ℂ)*(ν:ℂ)) σ).re = 0 := by
    simpa only [Complex.ofReal_mul] using real_parameter_damping (sgn*ν) σ
  exact ⟨hd.ge,mul_ne_zero (Complex.ofReal_ne_zero.mpr hsgn)
    (Complex.ofReal_ne_zero.mpr hν.ne')⟩

theorem pia_real_state_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 0 < X) :
    ContinuousOn (fun ν : ℝ => value p ell σ (-(ν:ℂ)) X) (Ioi 0) ∧
    ContinuousOn (fun ν : ℝ => first p ell σ (-(ν:ℂ)) X) (Ioi 0) := by
  have hm : MapsTo (fun ν : ℝ => -(ν:ℂ)) (Ioi 0) (closedRayDamping σ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
      pia_real_parameter_maps σ (-1) (by norm_num)
  have hc := outgoing_closed_parameter_continuous p ell hell hX hσ 0
  have hparam : ContinuousOn (fun ν : ℝ => -(ν:ℂ)) (Ioi 0) := by fun_prop
  constructor
  · apply (hc.1.comp hparam hm).congr
    intro ν _
    exact value_eq_outgoing p ell σ (-(ν:ℂ)) X
  · apply (hc.2.comp hparam hm).congr
    intro ν hν
    exact first_eq_outgoing p ell hell hσ (hm hν).2 (hm hν).1 hX

theorem pia_strength_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ContinuousOn (piaStrength p ell) (Ioi 0) := by
  have hl := pia_real_state_continuous p ell hell (σ:=1) (X:=1) (Or.inl rfl) (by norm_num)
  have hr := pia_real_state_continuous p ell hell (σ:= -1) (X:=1) (Or.inr rfl) (by norm_num)
  unfold piaStrength piaPairW RWZ.wronskian
  apply ((hl.1.mul hr.2).sub (hr.1.mul hl.2)).div (by fun_prop)
  intro ν hν
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hν.ne')

end RWZ.RightJost
