import RWZ.LowFrequencyBranchFirstUniformSplit

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter
open scoped Topology

theorem divided_tail_difference_bound {ν c u C : ℝ} {x y : ℂ}
    (hν : 0<ν) (hc : 0<c) (hC : 0≤C) (hu : c/ν≤u)
    (hx : ‖x‖≤C/(1+u)) (hy : ‖y‖≤C/(1+u)) :
    ‖(x-y)/(-(ν:ℂ))‖≤2*C/c := by
  have hup : 0<u := (div_pos hc hν).trans_le hu
  have hden : c≤ν*(1+u) := by
    have h := (div_le_iff₀ hν).mp hu
    nlinarith
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
  calc
    _ ≤ (C/(1+u)+C/(1+u))/ν := div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add hx hy)) hν.le
    _ = (2*C)/(ν*(1+u)) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hc hden

theorem first_difference_algebra (F N e d x y s L a b p : ℂ)
    (hs : s≠0) (hF : F=N+x-y) (hN : N=e+s*d) :
    F/s+L-p=e/s+(d-a+b)+(x-y)/s+(L+a)-b-p := by
  rw [hF,hN]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [hs]
  ring

theorem norm_six_terms (a b c d e f : ℂ) :
    ‖a+b+c+d-e-f‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a+b) c
  have h3 := norm_add_le (a+b+c) d
  have h4 := norm_sub_le (a+b+c+d) e
  have h5 := norm_sub_le (a+b+c+d-e) f
  linarith

theorem physical_phase_norm {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ‖((σ*Real.pi:ℝ):ℂ)*Complex.I‖=Real.pi := by
  rcases hσ with rfl|rfl <;> simp [norm_mul,abs_of_pos Real.pi_pos]

theorem constant_plus_weight {a b x : ℝ} (ha : 0≤a) (hx : 0≤x) :
    a+b*(1+x)≤(a+b)*(1+x) := by nlinarith [mul_nonneg ha hx]

end RWZ.LowFrequencyBranchFirst.Uniform
