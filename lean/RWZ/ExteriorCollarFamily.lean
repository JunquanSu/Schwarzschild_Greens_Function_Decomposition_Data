import RWZ.ExteriorCollarEnergy
import RWZ.ExteriorCollarPropagation
import RWZ.ExteriorCollarClosedDescent

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex
open scoped Topology

/-- One physical bank collar. All spatial geometry is fixed on its
frequency disk; the normalized second row is U_X/(-s). -/
noncomputable def collarFamily (p : Parity) (ell : ℕ) (a R B sig : ℝ) (s : ℂ) : RadialState :=
  descentState p ell (1/R) B (collarTilt a R) sig s B

theorem collar_family_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R B sig : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hB : farHeight < B)
    (hsig : sig = 1 ∨ sig = -1) :
    AnalyticOnNhd ℂ (collarFamily p ell a R B sig) (closedBall (-(R:ℂ)) a) := by
  have hh := (collar_tilt_control ha hR).2.2.2.1
  have hr := descent_parameter_holomorphic p ell hell hh
    (collar_disk_admissible ha hR hB.le hsig) B
  apply hr.mono
  intro s hs
  change 0 < (damping s (collarTilt a R) sig).re
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (collar_disk_damping ha hR hsig hn)

theorem collar_family_uniform_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : farHeight < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R sig : ℝ) (s : ℂ),
      8*(a+1) ≤ R → (sig = 1 ∨ sig = -1) → s ∈ closedBall (-(R:ℂ)) a →
      ‖collarFamily p ell a R B sig s‖ ≤ K := by
  obtain ⟨K,hK,hb⟩ := collar_endpoint_energy p ell hell ha hB
  refine ⟨K+1,by positivity,?_⟩
  intro R sig s hR hsig hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have he := hb R sig s hR hsig hn
  change horizonLowerEnergy (collarFamily p ell a R B sig s).1 (collarFamily p ell a R B sig s).2 ≤ K at he
  simp only [horizonLowerEnergy,Complex.normSq_eq_norm_sq] at he
  change max ‖(collarFamily p ell a R B sig s).1‖ ‖(collarFamily p ell a R B sig s).2‖ ≤ K+1
  apply max_le <;> nlinarith [norm_nonneg (collarFamily p ell a R B sig s).1,
    norm_nonneg (collarFamily p ell a R B sig s).2,sq_nonneg ‖(collarFamily p ell a R B sig s).1‖,
    sq_nonneg ‖(collarFamily p ell a R B sig s).2‖]

/-- The collar restricts to the ACTUAL frozen closed-damping spatial
Jost at h=1/R, including the axis value on its specified bank. -/
theorem collar_family_physical_bank (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R B sig : ℝ} {s : ℂ} (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hB : farHeight < B)
    (hsig : sig = 1 ∨ sig = -1) (hs : s ∈ closedBall (-(R:ℂ)) a)
    (hd0 : 0 ≤ (ExteriorJost.damping s sig).re) :
    collarFamily p ell a R B sig s =
      (ExteriorJost.outgoingJost p ell (1/R) sig s 0,
       ExteriorJost.outgoingPrime p ell (1/R) sig s 0/(-s)) := by
  obtain ⟨_,_,heta,hh,hh1⟩ := collar_tilt_control ha hR
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hs0 := (collar_disk_frequency_control ha hR hn).2.1
  have hsd : s ∈ dampingDomain (collarTilt a R) sig :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (collar_disk_damping ha hR hsig hn)
  have he := descent_physical_closed_bank p ell hell hh hh1 hB heta hsig hsd hs0 hd0
    (by linarith [far_height_large] : 0 ≤ B)
  change descentState p ell (1/R) B (collarTilt a R) sig s B = _
  rw [he,verticalState,descent_endpoint]
  have hx : exteriorRayPoint (1/R) 0 sig 0 = ((1/R:ℝ):ℂ) := by simp [exteriorRayPoint]
  rw [←hx,ExteriorJost.spatial_jost_ray,
    (ExteriorJost.spatial_jost_derivative_ray p ell hell hh hsig hs0 hd0 0).deriv]

end RWZ.ExteriorCollar
