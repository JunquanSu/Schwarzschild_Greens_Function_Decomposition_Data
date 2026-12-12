import RWZ.NonLatticeCutPoleLeftMatching
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Complex
open NegativeRadialContinuation
open scoped Topology

theorem actual_unit_rows_error {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r.re< -4*Far.cutoff L β) :
    ‖value L β r/Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase r)-1‖≤8*(L+3)/(β*(-r.re)) ∧
    ‖first L β r/(((β:ℂ)/2)*Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase r))-1‖
      ≤8*(L+3)/(β*(-r.re))+256*(L+3)/(β^2*(-r.re)^2) := by
  have ha := Far.cutoff_ge_one L β
  have hrU : r∈NegativeRadialJost.domain (Far.cutoff L β) := by
    change r.re< -Far.cutoff L β
    linarith
  rw [(actual_far_rows hL hβ).1 hrU,(actual_far_rows hL hβ).2 hrU]
  exact Far.actual_unit_rows_error hL hβ hr

theorem actual_negative_real_unit_rows {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    Tendsto (fun x : ℝ=>value L β (-(x:ℂ))/Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ)))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ=>first L β (-(x:ℂ))/(((β:ℂ)/2)*Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ))))) atTop (𝓝 1) := by
  have hvalue : (fun x : ℝ=>Far.value L β (-(x:ℂ))) =ᶠ[atTop]
      (fun x : ℝ=>value L β (-(x:ℂ))) := by
    filter_upwards [eventually_gt_atTop (Far.cutoff L β)] with x hx
    exact ((actual_far_rows hL hβ).1 (by change -x< -Far.cutoff L β;linarith)).symm
  have hfirst : (fun x : ℝ=>Far.first L β (-(x:ℂ))) =ᶠ[atTop]
      (fun x : ℝ=>first L β (-(x:ℂ))) := by
    filter_upwards [eventually_gt_atTop (Far.cutoff L β)] with x hx
    exact ((actual_far_rows hL hβ).2 (by change -x< -Far.cutoff L β;linarith)).symm
  have hu := Far.actual_negative_real_unit_rows hL hβ
  exact ⟨hu.1.congr' (hvalue.div (EventuallyEq.rfl)),hu.2.congr' (hfirst.div (EventuallyEq.rfl))⟩

theorem actual_nonzero_left_tail {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) (B : ℝ) :
    ∃x : ℝ,B<x ∧ value L β (-(x:ℂ))≠0 := by
  have ht := (actual_negative_real_unit_rows hL hβ).1
  have hn := ht.eventually (eventually_ne_nhds (show (1:ℂ)≠0 by norm_num))
  obtain ⟨x,hx,hv⟩ := ((eventually_gt_atTop B).and hn).exists
  refine ⟨x,hx,?_⟩
  intro h
  apply hv
  rw [h,zero_div]

end RWZ.NonLatticeCutPole.Left
