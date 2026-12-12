import RWZ.NegativeRadialJostState

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Metric Complex
open scoped Topology

theorem far_disk_geometry {L : ℝ} {N : ℕ} {r w : ℂ}
    (hr : r.re< -4*cutoff L N) (hw : dist w r≤ -r.re/4) :
    w.re< -2*cutoff L N ∧ (-r.re)/2≤ -w.re := by
  have hh := Complex.re_le_norm (w-r)
  rw [←dist_eq_norm] at hh
  simp only [sub_re] at hh
  have ha := cutoff_ge_one L N
  constructor <;> linarith

theorem envelope_deriv_bound {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r.re< -4*cutoff L N) :
    ‖deriv (envelope L N) r‖≤64*(L+3)/((N:ℝ)*(-r.re)^2) := by
  have ha := cutoff_ge_one L N
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hx : 0< -r.re := by linarith
  have hrr : 0< -r.re/4 := by positivity
  let f : ℂ→ℂ := fun w=>envelope L N w-1
  have hf : AnalyticOnNhd ℂ f (domain (cutoff L N)) :=
    (envelope_analytic_bound hL hN).1.sub analyticOnNhd_const
  have hball : closedBall r (-r.re/4)⊆domain (cutoff L N) := by
    intro w hw
    have hh := (far_disk_geometry hr (mem_closedBall.mp hw)).1
    change w.re< -cutoff L N
    linarith
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrr
    (hf.differentiableOn.diffContOnCl_ball hball) (C:=16*(L+3)/((N:ℝ)*(-r.re))) (by
      intro w hw
      have hg := far_disk_geometry hr (mem_closedBall.mp (sphere_subset_closedBall hw))
      apply (envelope_value_error hL hN hg.1).trans
      calc
        _ ≤ 8*(L+3)/((N:ℝ)*((-r.re)/2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hg.2 hn.le)
        _ = _ := by ring)
  have hrU : r∈domain (cutoff L N) := by change r.re< -cutoff L N;linarith
  have hd := (((envelope_analytic_bound hL hN).1 r hrU).differentiableAt.hasDerivAt).sub_const 1
  rw [hd.deriv] at hb
  apply hb.trans_eq
  field_simp
  ring

theorem flux_far_bound {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r.re< -4*cutoff L N) :
    ‖flux L N r‖≤128*(L+3)/((N:ℝ)*(-r.re)^2) := by
  have ha := cutoff_ge_one L N
  have hnr : 1≤‖r‖ := by
    have hh := Complex.re_le_norm (-r)
    simp only [neg_re,norm_neg] at hh
    linarith
  have hnp : 0<‖r‖ := lt_of_lt_of_le zero_lt_one hnr
  have hratio : ‖(r-1)/r‖≤2 := by
    rw [norm_div]
    apply (div_le_iff₀ hnp).mpr
    apply (norm_sub_le r 1).trans
    simp only [norm_one]
    linarith
  have hrU : r∈domain (cutoff L N) := by change r.re< -cutoff L N;linarith
  rw [flux_deriv_dictionary hL hN hrU,norm_mul]
  calc
    _ ≤ 2*(64*(L+3)/((N:ℝ)*(-r.re)^2)) := mul_le_mul hratio
      (envelope_deriv_bound hL hN hr) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem value_unit_dictionary (L : ℝ) (N : ℕ) (r : ℂ) :
    value L N r/Complex.exp (((N:ℂ)/2)*phase r)=envelope L N r := by
  unfold value
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem first_unit_dictionary {N : ℕ} (hN : 0<N) (L : ℝ) (r : ℂ) :
    first L N r/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*phase r))=
      envelope L N r+flux L N r/((N:ℂ)/2) := by
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold first
  field_simp
  ring

theorem actual_unit_rows_error {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r.re< -4*cutoff L N) :
    ‖value L N r/Complex.exp (((N:ℂ)/2)*phase r)-1‖≤8*(L+3)/((N:ℝ)*(-r.re)) ∧
    ‖first L N r/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*phase r))-1‖
      ≤8*(L+3)/((N:ℝ)*(-r.re))+256*(L+3)/((N:ℝ)^2*(-r.re)^2) := by
  have ha := cutoff_ge_one L N
  have hr2 : r.re< -2*cutoff L N := by linarith
  refine ⟨by rw [value_unit_dictionary];exact envelope_value_error hL hN hr2,?_⟩
  rw [first_unit_dictionary hN]
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hnorm : ‖(N:ℂ)/2‖=(N:ℝ)/2 := by rw [norm_div,Complex.norm_natCast];norm_num
  calc
    _ = ‖(envelope L N r-1)+flux L N r/((N:ℂ)/2)‖ := by congr 1;ring
    _ ≤ ‖envelope L N r-1‖+‖flux L N r/((N:ℂ)/2)‖ := norm_add_le _ _
    _ ≤ 8*(L+3)/((N:ℝ)*(-r.re))+(128*(L+3)/((N:ℝ)*(-r.re)^2))/((N:ℝ)/2) := by
      rw [norm_div,hnorm]
      exact add_le_add (envelope_value_error hL hN hr2)
        (div_le_div_of_nonneg_right (flux_far_bound hL hN hr) (by positivity))
    _ = _ := by ring

theorem flux_negative_real_zero {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    Tendsto (fun x : ℝ=>flux L N (-(x:ℂ))) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have he : Tendsto (fun x : ℝ=>128*(L+3)/((N:ℝ)*x^2)) atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x:=128*(L+3)/(N:ℝ))).mul
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).pow 2)
    convert hi using 1
    · ext x;ring
    · ring
  apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ he
  filter_upwards [eventually_gt_atTop (4*cutoff L N)] with x hx
  have hh : (-(x:ℂ)).re< -4*cutoff L N := by simp only [neg_re,ofReal_re];linarith
  simpa only [neg_re,ofReal_re,neg_neg] using flux_far_bound hL hN hh

theorem actual_negative_real_unit_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    Tendsto (fun x : ℝ=>value L N (-(x:ℂ))/Complex.exp (((N:ℂ)/2)*phase (-(x:ℂ)))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ=>first L N (-(x:ℂ))/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*phase (-(x:ℂ))))) atTop (𝓝 1) := by
  constructor
  · simpa only [value_unit_dictionary] using envelope_negative_real_unit hL hN
  · have h := (envelope_negative_real_unit hL hN).add ((flux_negative_real_zero hL hN).div_const ((N:ℂ)/2))
    simpa only [first_unit_dictionary hN,zero_div,add_zero] using h

end RWZ.NegativeRadialJost
