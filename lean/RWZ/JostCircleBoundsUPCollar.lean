import RWZ.JostCircleBoundsHorizon
import RWZ.ContinuedUPIdentification
import RWZ.ExteriorJostUniform
import RWZ.RightJostConnectionPhysical

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

/-- SAME actual continued UP with its spatial derivative, normalized by s.
The natural outgoing normalization -s is not substituted for this row. -/
noncomputable def jostCircleUPState (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  (ContinuedUP.value p ell σ s X,ContinuedUP.first p ell σ s X/s)

noncomputable def jostCircleUPCollarConstant (K : ℝ) : ℝ := Real.exp (K+1)*(1+K)

theorem jost_circle_bounds_UP_collar_constant_positive {K : ℝ} (hK : 0 < K) :
    0 < jostCircleUPCollarConstant K := by unfold jostCircleUPCollarConstant; positivity

/-- Actual global extension agrees with the SAME outgoing seed at ANY
positive collar, by the frozen two-row finite-IVP identification. -/
theorem jost_circle_bounds_UP_seed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : s ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 ≤ (damping s σ).re) (h : ℝ) (hh : 0 < h) :
    ContinuedUP.value p ell σ s h = outgoingJost p ell h σ s 0 ∧
    ContinuedUP.first p ell σ s h = outgoingPrime p ell h σ s 0 := by
  have he := ContinuedUP.state_eq_spatial p ell hell hσ hs hd hh
  have hp := (spatial_jost_derivative_ray p ell hell hh hσ hs hd 0).deriv
  have hx : exteriorRayPoint h 0 σ 0 = (h:ℂ) := by simp [exteriorRayPoint]
  rw [hx] at hp
  exact ⟨(congrArg Prod.fst he).trans (RightJost.value_eq_outgoing p ell σ s h),
    (congrArg Prod.snd he).trans hp⟩

/-- ACTUAL two-row collar bound from the physical C/h mass theorem. It
holds on every admissible closed bank, without any Re(s) sign restriction. -/
theorem jost_circle_bounds_UP_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 ≤ ‖s‖ → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ (damping s σ).re →
      ‖jostCircleUPState p ell σ s (1/‖s‖)‖ ≤ jostCircleUPCollarConstant K := by
  obtain ⟨K,hK,hb⟩ := physical_outgoing_state_bound p ell hell
  refine ⟨K,hK,?_⟩
  intro s hR σ hσ hd
  have hn : 0 < ‖s‖ := by linarith
  have hs : s ≠ 0 := norm_pos_iff.mp hn
  have hh : 0 < 1/‖s‖ := one_div_pos.mpr hn
  have hh1 : 1/‖s‖ ≤ 1 := (div_le_one hn).mpr hR
  have hz := hb (1/‖s‖) σ s 0 hh hh1 hσ hs hd
  have hx : exteriorRayPoint (1/‖s‖) 0 σ 0 = ((1/‖s‖:ℝ):ℂ) := by simp [exteriorRayPoint]
  have hc : K/(‖s‖*(1/‖s‖)) = K := by field_simp
  rw [hx,hc] at hz
  let E := Complex.exp (-s*((1/‖s‖:ℝ):ℂ))
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE : ‖E‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hq : |s.re|/‖s‖ ≤ 1 := (div_le_one hn).mpr (Complex.abs_re_le_norm s)
    have hm : -s.re ≤ |s.re| := neg_le_abs _
    have hr := div_le_div_of_nonneg_right hm hn.le
    have hid : (-s*((1/‖s‖:ℝ):ℂ)).re = -s.re/‖s‖ := by simp [Complex.mul_re]; ring
    rw [hid]
    exact hr.trans hq
  have hv : ‖outgoingJost p ell (1/‖s‖) σ s 0‖ ≤ Real.exp K*‖E‖ := by
    exact (div_le_iff₀ (norm_pos_iff.mpr hE0)).mp (by simpa only [norm_div] using hz.1)
  have hp : ‖outgoingPrime p ell (1/‖s‖) σ s 0/s‖ ≤ (Real.exp K*(1+K))*‖E‖ := by
    have hid (v : ℂ) : ‖v/s‖ = ‖v/(-s*E)‖*‖E‖ := by
      rw [norm_div,norm_div,norm_mul,norm_neg]
      field_simp [hn.ne',(norm_pos_iff.mpr hE0).ne']
      <;> ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)
  rw [jostCircleUPState,Prod.norm_def,(jost_circle_bounds_UP_seed p ell hell s hs σ hσ hd _ hh).1,
    (jost_circle_bounds_UP_seed p ell hell s hs σ hσ hd _ hh).2]
  dsimp only
  unfold jostCircleUPCollarConstant
  rw [Real.exp_add]
  apply max_le
  · have h := hv.trans (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)
    exact h.trans (le_mul_of_one_le_right
      (mul_nonneg (Real.exp_pos K).le (Real.exp_pos (1:ℝ)).le) (by linarith))
  · exact hp.trans (by
      have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ Real.exp K*(1+K) by positivity)
      convert h using 1 <;> ring)

end RWZ
