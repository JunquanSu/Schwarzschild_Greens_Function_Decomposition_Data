import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RWZ.SphericalRHPSeparation
open Complex Polynomial

/-- Explicit root factor on the whole closed RHP. -/
theorem root_factor_lower {r : ℂ} (hr : r.re<0) {z : ℂ} (hz : 0≤z.re) :
    ((-r.re)/(1+‖r‖-r.re))*(1+‖z‖)≤‖z-r‖ := by
  have hδ : 0< -r.re := neg_pos.mpr hr
  have hden : 0<1+‖r‖-r.re := by linarith [norm_nonneg r]
  have hd : -r.re≤‖z-r‖ := by
    have h := Complex.re_le_norm (z-r)
    simp only [Complex.sub_re] at h
    linarith
  have ht : ‖z‖≤‖z-r‖+‖r‖ := by
    calc
      _ = ‖(z-r)+r‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_left ht hδ.le,
    mul_le_mul_of_nonneg_right hd (show 0≤1+‖r‖ by positivity)]

theorem root_factor_positive {r : ℂ} (hr : r.re<0) :
    0<(-r.re)/(1+‖r‖-r.re) := by
  apply div_pos (neg_pos.mpr hr)
  linarith [norm_nonneg r]

/-- Repeated roots are retained in the actual multiset product. -/
theorem root_multiset_lower (rs : Multiset ℂ) (hr : ∀ r∈rs,r.re<0) :
    ∃ c : ℝ,0<c ∧ ∀ z : ℂ,0≤z.re →
      c*(1+‖z‖)^rs.card≤(rs.map (fun r => ‖z-r‖)).prod := by
  classical
  induction rs using Multiset.induction_on with
  | empty =>
    refine ⟨1,by norm_num,?_⟩
    intro z hz
    simp
  | @cons r rs ih =>
    obtain ⟨d,hd,hde⟩ := ih (fun r hm => hr r (Multiset.mem_cons_of_mem hm))
    let c : ℝ := (-r.re)/(1+‖r‖-r.re)
    have hc : 0<c := root_factor_positive (hr r (Multiset.mem_cons_self _ _))
    refine ⟨c*d,mul_pos hc hd,?_⟩
    intro z hz
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
    calc
      _ = (c*(1+‖z‖))*(d*(1+‖z‖)^rs.card) := by rw [pow_succ];ring
      _ ≤ _ := mul_le_mul (root_factor_lower (hr r (Multiset.mem_cons_self _ _)) hz)
        (hde z hz) (by positivity) (norm_nonneg _)

end RWZ.SphericalRHPSeparation
