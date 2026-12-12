import RWZ.LowFrequencyBranchFirstUniformDensity

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter
open scoped Topology

theorem principal_log_norm_bound (w : ℂ) :
    ‖Complex.log w‖≤|Real.log ‖w‖|+Real.pi := by
  unfold Complex.log
  exact (norm_add_le _ _).trans (by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    exact add_le_add_left (Complex.abs_arg_le_pi w) _)

theorem log_between_bound {x a b : ℝ} (ha : 0<a) (hax : a≤x) (hxb : x≤b) :
    |Real.log x|≤|Real.log a|+|Real.log b| := by
  have hx : 0<x := ha.trans_le hax
  have hlo := Real.log_le_log ha hax
  have hhi := Real.log_le_log hx hxb
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b),abs_nonneg (Real.log a)]

theorem actual_ray_log_growth {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ,0<D ∧ ∀ t : ℝ,0≤t →
      ‖Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖≤D*(1+Real.log (1+t)) := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨|Real.log c|+|Real.log C|+Real.pi+1,by positivity,fun t ht => ?_⟩
  have him : |(exteriorRayPoint A 0 σ t).im|=t := by
    rcases hσ with rfl|rfl <;> simp only [exterior_ray_im,one_mul,neg_one_mul,abs_neg,abs_of_nonneg ht]
  have hg := hgeom (exteriorRayPoint A 0 σ t) (by simp only [exterior_ray_re,zero_mul,add_zero])
  rw [him] at hg
  have hwp : 0<1+t := by linarith
  have hnorm : 0<‖exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖ := (mul_pos hc hwp).trans_le hg.1
  have hl := Real.log_le_log (mul_pos hc hwp) hg.1
  have hu := Real.log_le_log hnorm hg.2
  rw [Real.log_mul hc.ne' hwp.ne'] at hl
  rw [Real.log_mul hC.ne' hwp.ne'] at hu
  have hnonneg : 0≤Real.log (1+t) := Real.log_nonneg (by linarith)
  have habs : |Real.log ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖|≤
      |Real.log c|+|Real.log C|+Real.log (1+t) := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log c),abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C),abs_nonneg (Real.log c)]
  have hn := principal_log_norm_bound (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
  nlinarith [abs_nonneg (Real.log c),abs_nonneg (Real.log C),Real.pi_pos]

theorem frequency_log_annulus {ν a b : ℝ} {w : ℂ}
    (hν : 0<ν) (ha : 0<a) (hlo : a≤ν*‖w‖) (hhi : ν*‖w‖≤b) :
    ‖(Real.log ν:ℂ)+Complex.log w‖≤|Real.log a|+|Real.log b|+Real.pi := by
  have hw : 0<‖w‖ := by nlinarith [norm_nonneg w]
  have he : (Real.log ν:ℂ)+Complex.log w=
      (Real.log (ν*‖w‖):ℂ)+(Complex.arg w:ℂ)*Complex.I := by
    rw [Real.log_mul hν.ne' hw.ne']
    unfold Complex.log
    push_cast
    ring
  rw [he]
  have hn := norm_add_le (Real.log (ν*‖w‖):ℂ) ((Complex.arg w:ℂ)*Complex.I)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hn
  exact hn.trans (add_le_add (log_between_bound ha hlo hhi) (Complex.abs_arg_le_pi w))

theorem actual_cutoff_log_bound {A σ c : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (hc : 0<c) :
    ∃ D : ℝ,0<D ∧ ∀ ν : ℝ,0<ν → ν≤1 →
      ‖(Real.log ν:ℂ)+Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ (c/ν)))‖≤D := by
  obtain ⟨cR,CR,hcR,hCR,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨|Real.log (cR*c)|+|Real.log (CR*(1+c))|+Real.pi+1,by positivity,fun ν hν hν1 => ?_⟩
  have ht : 0<c/ν := div_pos hc hν
  have him : |(exteriorRayPoint A 0 σ (c/ν)).im|=c/ν := by
    rcases hσ with rfl|rfl <;> simp only [exterior_ray_im,one_mul,neg_one_mul,abs_neg,abs_of_pos ht]
  have hg := hgeom (exteriorRayPoint A 0 σ (c/ν)) (by simp only [exterior_ray_re,zero_mul,add_zero])
  rw [him] at hg
  have hm : ν*(c/ν)=c := mul_div_cancel₀ c hν.ne'
  have hlo : cR*c≤ν*‖exteriorAnalyticRho (exteriorRayPoint A 0 σ (c/ν))‖ := by
    have h := mul_le_mul_of_nonneg_left hg.1 hν.le
    nlinarith
  have hhi : ν*‖exteriorAnalyticRho (exteriorRayPoint A 0 σ (c/ν))‖≤CR*(1+c) := by
    have h := mul_le_mul_of_nonneg_left hg.2 hν.le
    nlinarith
  exact (frequency_log_annulus hν (mul_pos hcR hc) hlo hhi).trans (by linarith)

theorem frequency_log_large_start {ν c t : ℝ}
    (hν : 0<ν) (hν1 : ν≤1) (hc : 0<c) (ht : c/ν≤t) :
    |Real.log ν|≤Real.log (1+t)+|Real.log c| := by
  have htp : 0<t := (div_pos hc hν).trans_le ht
  have hct : c≤ν*t := by have h:=(div_le_iff₀ hν).mp ht; nlinarith
  have hl := Real.log_le_log hc hct
  rw [Real.log_mul hν.ne' htp.ne'] at hl
  rw [abs_of_nonpos (Real.log_nonpos hν.le hν1)]
  have hm := Real.log_le_log htp (show t≤1+t by linarith)
  linarith [neg_le_abs (Real.log c)]

end RWZ.LowFrequencyBranchFirst.Uniform
