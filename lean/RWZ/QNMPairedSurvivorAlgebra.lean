import RWZ.QNMPairedSurvivorBasic

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Mathematical sequence expansion instrument, not a physical matching
premise. Actual final wrappers will discharge each instance internally. -/
def FirstExpansion (f : ℕ→ℂ) (a : ℂ) : Prop :=
  ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →‖f n-(1+a*eps n)‖≤C/realCenter n

theorem FirstExpansion.mul {f g : ℕ→ℂ} {a b : ℂ}
    (hf : FirstExpansion f a) (hg : FirstExpansion g b) :
    FirstExpansion (fun n=>f n*g n) (a+b) := by
  obtain ⟨Nf,Cf,hCf,hf⟩ := hf
  obtain ⟨Ng,Cg,hCg,hg⟩ := hg
  let C := Cf*(Cg+1+‖b‖)+(1+‖a‖)*Cg+‖a‖*‖b‖
  refine ⟨max Nf (max Ng 2),C+1,by dsimp [C];positivity,?_⟩
  intro n hn
  have hnf := (le_max_left _ _).trans hn
  have hng := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : (2:ℝ)≤(n:ℝ) := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hR1 : 1≤realCenter n := by unfold realCenter;linarith
  have hRp := realCenter_pos n
  have hnorm (c : ℂ) : ‖1+c*eps n‖≤1+‖c‖ := by
    exact (norm_add_le _ _).trans (by rw [norm_one,norm_mul];nlinarith [eps_norm_le_one n hR1,norm_nonneg c])
  have hgn : ‖g n‖≤Cg+1+‖b‖ := by
    have hh := norm_add_le (g n-(1+b*eps n)) (1+b*eps n)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add ((hg n hng).trans (div_le_self hCg.le hR1)) (hnorm b)).trans_eq (by ring))
  have hid : f n*g n-(1+(a+b)*eps n)=
      (f n-(1+a*eps n))*g n+(1+a*eps n)*(g n-(1+b*eps n))+(a*b)*(eps n)^2 := by ring
  rw [hid]
  calc
    _ ≤ ‖(f n-(1+a*eps n))*g n‖+‖(1+a*eps n)*(g n-(1+b*eps n))‖+‖(a*b)*(eps n)^2‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (Cf/realCenter n)*(Cg+1+‖b‖)+(1+‖a‖)*(Cg/realCenter n)+(‖a‖*‖b‖)/realCenter n := by
      rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,eps_norm_sq]
      exact add_le_add (add_le_add
        (mul_le_mul (hf n hnf) hgn (norm_nonneg _) (by positivity))
        (mul_le_mul (hnorm a) (hg n hng) (norm_nonneg _) (by positivity))) (le_of_eq (by ring))
    _ = C/realCenter n := by dsimp [C];ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hRp.le

theorem FirstExpansion.quarter {f : ℕ→ℂ} {a : ℂ} (hf : FirstExpansion f a) :
    FirstExpansion (fun n=>(3+f n)/4) (a/4) := by
  obtain ⟨N,C,hC,hf⟩ := hf
  refine ⟨N,C/4,by positivity,?_⟩
  intro n hn
  rw [show (3+f n)/4-(1+(a/4)*eps n)=(f n-(1+a*eps n))/4 by ring,norm_div,Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (hf n hn) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

theorem firstExpansion_eta (ell : ℕ) :
    FirstExpansion (fun n=>1-(QNMFirstCorrection.alpha ell:ℂ)*eps n) (-(QNMFirstCorrection.alpha ell:ℂ)) := by
  refine ⟨0,1,by norm_num,?_⟩
  intro n _
  rw [show (1-(QNMFirstCorrection.alpha ell:ℂ)*eps n)-(1+(-(QNMFirstCorrection.alpha ell:ℂ))*eps n)=0 by ring,norm_zero]
  exact div_nonneg (by norm_num) (realCenter_pos n).le

theorem firstExpansion_eta_inverse (ell : ℕ) (hell : 2≤ell) :
    FirstExpansion (fun n=>(1-(QNMFirstCorrection.alpha ell:ℂ)*eps n)⁻¹) (QNMFirstCorrection.alpha ell:ℂ) := by
  let a := (QNMFirstCorrection.alpha ell:ℂ)
  refine ⟨0,‖a‖^2+1,by positivity,?_⟩
  intro n _
  have hr : 1≤1-QNMFirstCorrection.alpha ell*(1/Real.sqrt (realCenter n)) := by
    have ha := QNMFirstCorrection.alpha_negative ell hell
    have he : 0≤1/Real.sqrt (realCenter n) := by positivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le he]
  have hn : 1≤‖1-a*eps n‖ := by
    rw [eps_coe]
    change 1≤‖(1:ℂ)-(QNMFirstCorrection.alpha ell:ℂ)*((1/Real.sqrt (realCenter n):ℝ):ℂ)‖
    rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hr.trans (le_abs_self _)
  have hne : 1-a*eps n≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hn)
  have hid : (1-a*eps n)⁻¹-(1+a*eps n)=(a*eps n)^2/(1-a*eps n) := by field_simp;ring
  rw [hid,norm_div,norm_pow,norm_mul,mul_pow,eps_norm_sq]
  have hRp := realCenter_pos n
  calc
    _ ≤ ‖a‖^2*(1/realCenter n) := div_le_self (by positivity) hn
    _ = ‖a‖^2/realCenter n := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hRp.le

end RWZ.QNMPairedSurvivor
