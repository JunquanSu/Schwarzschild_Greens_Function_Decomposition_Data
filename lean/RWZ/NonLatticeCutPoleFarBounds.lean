import RWZ.NonLatticeCutPoleFarState

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Metric Complex NegativeRadialJost
open scoped Topology

theorem far_disk_geometry {L : ℝ} {β : ℝ} {r w : ℂ}
    (hr : r.re< -4*cutoff L β) (hw : dist w r≤ -r.re/4) :
    w.re< -2*cutoff L β ∧ (-r.re)/2≤ -w.re := by
  have hh := Complex.re_le_norm (w-r)
  rw [←dist_eq_norm] at hh
  simp only [sub_re] at hh
  have ha := cutoff_ge_one L β
  constructor <;> linarith

theorem envelope_deriv_bound {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r.re< -4*cutoff L β) :
    ‖deriv (envelope L β) r‖≤64*(L+3)/(β*(-r.re)^2) := by
  have ha := cutoff_ge_one L β
  have hn : 0<β := hβ
  have hx : 0< -r.re := by linarith
  have hrr : 0< -r.re/4 := by positivity
  let f : ℂ→ℂ := fun w=>envelope L β w-1
  have hf : AnalyticOnNhd ℂ f (domain (cutoff L β)) :=
    (envelope_analytic_bound hL hβ).1.sub analyticOnNhd_const
  have hball : closedBall r (-r.re/4)⊆domain (cutoff L β) := by
    intro w hw
    have hh := (far_disk_geometry hr (mem_closedBall.mp hw)).1
    change w.re< -cutoff L β
    linarith
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrr
    (hf.differentiableOn.diffContOnCl_ball hball) (C:=16*(L+3)/(β*(-r.re))) (by
      intro w hw
      have hg := far_disk_geometry hr (mem_closedBall.mp (sphere_subset_closedBall hw))
      apply (envelope_value_error hL hβ hg.1).trans
      calc
        _ ≤ 8*(L+3)/(β*((-r.re)/2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hg.2 hn.le)
        _ = _ := by ring)
  have hrU : r∈domain (cutoff L β) := by change r.re< -cutoff L β;linarith
  have hd := (((envelope_analytic_bound hL hβ).1 r hrU).differentiableAt.hasDerivAt).sub_const 1
  rw [hd.deriv] at hb
  apply hb.trans_eq
  field_simp
  ring

theorem flux_far_bound {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r.re< -4*cutoff L β) :
    ‖flux L β r‖≤128*(L+3)/(β*(-r.re)^2) := by
  have ha := cutoff_ge_one L β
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
  have hrU : r∈domain (cutoff L β) := by change r.re< -cutoff L β;linarith
  rw [flux_deriv_dictionary hL hβ hrU,norm_mul]
  calc
    _ ≤ 2*(64*(L+3)/(β*(-r.re)^2)) := mul_le_mul hratio
      (envelope_deriv_bound hL hβ hr) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem value_unit_dictionary (L : ℝ) (β : ℝ) (r : ℂ) :
    value L β r/Complex.exp (((β:ℂ)/2)*phase r)=envelope L β r := by
  unfold value
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem first_unit_dictionary {β : ℝ} (hβ : 0<β) (L : ℝ) (r : ℂ) :
    first L β r/(((β:ℂ)/2)*Complex.exp (((β:ℂ)/2)*phase r))=
      envelope L β r+flux L β r/((β:ℂ)/2) := by
  have hn : (β:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  unfold first
  field_simp
  ring

theorem actual_unit_rows_error {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r.re< -4*cutoff L β) :
    ‖value L β r/Complex.exp (((β:ℂ)/2)*phase r)-1‖≤8*(L+3)/(β*(-r.re)) ∧
    ‖first L β r/(((β:ℂ)/2)*Complex.exp (((β:ℂ)/2)*phase r))-1‖
      ≤8*(L+3)/(β*(-r.re))+256*(L+3)/(β^2*(-r.re)^2) := by
  have ha := cutoff_ge_one L β
  have hr2 : r.re< -2*cutoff L β := by linarith
  refine ⟨by rw [value_unit_dictionary];exact envelope_value_error hL hβ hr2,?_⟩
  rw [first_unit_dictionary hβ]
  have hn : 0<β := hβ
  have hnorm : ‖(β:ℂ)/2‖=β/2 := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ];norm_num
  calc
    _ = ‖(envelope L β r-1)+flux L β r/((β:ℂ)/2)‖ := by congr 1;ring
    _ ≤ ‖envelope L β r-1‖+‖flux L β r/((β:ℂ)/2)‖ := norm_add_le _ _
    _ ≤ 8*(L+3)/(β*(-r.re))+(128*(L+3)/(β*(-r.re)^2))/(β/2) := by
      rw [norm_div,hnorm]
      exact add_le_add (envelope_value_error hL hβ hr2)
        (div_le_div_of_nonneg_right (flux_far_bound hL hβ hr) (by positivity))
    _ = _ := by ring

theorem flux_negative_real_zero {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    Tendsto (fun x : ℝ=>flux L β (-(x:ℂ))) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have he : Tendsto (fun x : ℝ=>128*(L+3)/(β*x^2)) atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x:=128*(L+3)/β)).mul
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).pow 2)
    convert hi using 1
    · ext x;ring
    · ring
  apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ he
  filter_upwards [eventually_gt_atTop (4*cutoff L β)] with x hx
  have hh : (-(x:ℂ)).re< -4*cutoff L β := by simp only [neg_re,ofReal_re];linarith
  simpa only [neg_re,ofReal_re,neg_neg] using flux_far_bound hL hβ hh

theorem actual_negative_real_unit_rows {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    Tendsto (fun x : ℝ=>value L β (-(x:ℂ))/Complex.exp (((β:ℂ)/2)*phase (-(x:ℂ)))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ=>first L β (-(x:ℂ))/(((β:ℂ)/2)*Complex.exp (((β:ℂ)/2)*phase (-(x:ℂ))))) atTop (𝓝 1) := by
  constructor
  · simpa only [value_unit_dictionary] using envelope_negative_real_unit hL hβ
  · have h := (envelope_negative_real_unit hL hβ).add ((flux_negative_real_zero hL hβ).div_const ((β:ℂ)/2))
    simpa only [first_unit_dictionary hβ,zero_div,add_zero] using h

end RWZ.NonLatticeCutPole.Far
