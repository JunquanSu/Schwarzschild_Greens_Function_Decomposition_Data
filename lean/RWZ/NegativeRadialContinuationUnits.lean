import RWZ.NegativeRadialContinuationMatching

namespace RWZ.NegativeRadialContinuation
open Set Filter Complex
open scoped Topology

theorem actual_unit_rows_error {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r.re< -4*NegativeRadialJost.cutoff L N) :
    ‖value L N r/Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase r)-1‖≤8*(L+3)/((N:ℝ)*(-r.re)) ∧
    ‖first L N r/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase r))-1‖
      ≤8*(L+3)/((N:ℝ)*(-r.re))+256*(L+3)/((N:ℝ)^2*(-r.re)^2) := by
  have ha := NegativeRadialJost.cutoff_ge_one L N
  have hrU : r∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N) := by
    change r.re< -NegativeRadialJost.cutoff L N
    linarith
  rw [(actual_far_rows hL hN).1 hrU,(actual_far_rows hL hN).2 hrU]
  exact NegativeRadialJost.actual_unit_rows_error hL hN hr

theorem actual_negative_real_unit_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    Tendsto (fun x : ℝ=>value L N (-(x:ℂ))/Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ)))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ=>first L N (-(x:ℂ))/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (-(x:ℂ))))) atTop (𝓝 1) := by
  have hvalue : (fun x : ℝ=>NegativeRadialJost.value L N (-(x:ℂ))) =ᶠ[atTop]
      (fun x : ℝ=>value L N (-(x:ℂ))) := by
    filter_upwards [eventually_gt_atTop (NegativeRadialJost.cutoff L N)] with x hx
    exact ((actual_far_rows hL hN).1 (by change -x< -NegativeRadialJost.cutoff L N;linarith)).symm
  have hfirst : (fun x : ℝ=>NegativeRadialJost.first L N (-(x:ℂ))) =ᶠ[atTop]
      (fun x : ℝ=>first L N (-(x:ℂ))) := by
    filter_upwards [eventually_gt_atTop (NegativeRadialJost.cutoff L N)] with x hx
    exact ((actual_far_rows hL hN).2 (by change -x< -NegativeRadialJost.cutoff L N;linarith)).symm
  have hu := NegativeRadialJost.actual_negative_real_unit_rows hL hN
  exact ⟨hu.1.congr' (hvalue.div (EventuallyEq.rfl)),hu.2.congr' (hfirst.div (EventuallyEq.rfl))⟩

theorem actual_nonzero_left_tail {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (B : ℝ) :
    ∃x : ℝ,B<x ∧ value L N (-(x:ℂ))≠0 := by
  have ht := (actual_negative_real_unit_rows hL hN).1
  have hn := ht.eventually (eventually_ne_nhds (show (1:ℂ)≠0 by norm_num))
  obtain ⟨x,hx,hv⟩ := ((eventually_gt_atTop B).and hn).exists
  refine ⟨x,hx,?_⟩
  intro h
  apply hv
  rw [h,zero_div]

end RWZ.NegativeRadialContinuation
