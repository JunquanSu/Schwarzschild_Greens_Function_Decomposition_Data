import RWZ.NegativeRadialJostFamily

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Complex
open scoped Topology

theorem damping_phase_ratio (N : ℕ) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    damping N r t=Complex.exp ((N:ℂ)*phase (r-(t:ℂ)))/Complex.exp ((N:ℂ)*phase r) := by
  have hs : (r-(t:ℂ)).re<0 := by simp only [sub_re,ofReal_re];linarith
  rw [phase_exp N hs,phase_exp N hr]
  have he : Complex.exp ((N:ℂ)*(r-(t:ℂ)))=
      Complex.exp ((N:ℂ)*r)*Complex.exp (-(N:ℂ)*(t:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  have hd : 1-r≠0 := by
    intro hh
    have h := congrArg Complex.re hh
    simp only [sub_re,one_re,zero_re] at h
    linarith
  rw [he,show 1-(r-(t:ℂ))=1-r+(t:ℂ) by ring]
  unfold damping
  rw [div_pow]
  field_simp
  ring

theorem weighted_phase_bound (N : ℕ) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖Complex.exp ((N:ℂ)*phase (r-(t:ℂ)))‖≤‖Complex.exp ((N:ℂ)*phase r)‖ := by
  have h := damping_bound N hr ht
  rw [damping_phase_ratio N hr ht,norm_div] at h
  have hp : 0<‖Complex.exp ((N:ℂ)*phase r)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  simpa only [one_mul] using (div_le_iff₀ hp).mp h

def line (y x : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

@[simp] theorem line_re (y x : ℝ) : (line y x).re=x := by simp [line]

theorem line_shift (y x t : ℝ) : line y x-(t:ℂ)=line y (x-t) := by
  unfold line
  push_cast
  ring

theorem line_analytic (y : ℝ) : AnalyticOnNhd ℂ (fun z : ℂ=>z+(y:ℂ)*Complex.I) Set.univ :=
  fun _ _=>analyticAt_id.add analyticAt_const

theorem past_integral (g : ℝ→ℂ) (x : ℝ) :
    (∫t in Ioi 0,g (x-t))=∫u in Iic x,g u := by
  classical
  have heq : (fun t=>(Iio x).indicator g (x-t))=(Ioi (0:ℝ)).indicator (fun t=>g (x-t)) := by
    funext t
    by_cases ht : 0<t
    · have hu : x-t<x := by linarith
      simp [mem_Iio,mem_Ioi,ht,hu]
    · have hu : ¬x-t<x := by linarith
      simp [mem_Iio,mem_Ioi,ht,hu]
  rw [←integral_indicator measurableSet_Ioi,←heq,integral_sub_left_eq_self,
    integral_indicator measurableSet_Iio,integral_Iic_eq_integral_Iio]

theorem past_integrable_iff (g : ℝ→ℂ) (x : ℝ) :
    IntegrableOn (fun t=>g (x-t)) (Ioi 0) ↔ IntegrableOn g (Iio x) := by
  classical
  rw [←integrable_indicator_iff measurableSet_Ioi,←integrable_indicator_iff measurableSet_Iio]
  have heq : (fun t=>(Iio x).indicator g (x-t))=(Ioi (0:ℝ)).indicator (fun t=>g (x-t)) := by
    funext t
    by_cases ht : 0<t
    · have hu : x-t<x := by linarith
      simp [mem_Iio,mem_Ioi,ht,hu]
    · have hu : ¬x-t<x := by linarith
      simp [mem_Iio,mem_Ioi,ht,hu]
  rw [←heq]
  exact integrable_comp_sub_left _ x

end RWZ.NegativeRadialJost
