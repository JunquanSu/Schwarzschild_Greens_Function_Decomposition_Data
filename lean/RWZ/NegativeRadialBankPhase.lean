import RWZ.NegativeRadialBankGeometry

namespace RWZ.NegativeRadialBank
open Set Filter Complex
open scoped Topology

theorem radial_log_upper {r : ℂ} (hi : 0<r.im) :
    Complex.log (r-1)=Complex.log (1-r)+(Real.pi:ℂ)*Complex.I := by
  have ha : Complex.arg (r-1)=Complex.arg (1-r)+Real.pi := by
    rw [show 1-r= -(r-1) by ring,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hi)]
    ring
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.log_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero]
    exact congrArg Real.log (norm_sub_rev r 1)
  · simpa only [Complex.add_im,Complex.log_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] using ha

theorem radial_log_lower {r : ℂ} (hi : r.im<0) :
    Complex.log (r-1)=Complex.log (1-r)-(Real.pi:ℂ)*Complex.I := by
  have ha : Complex.arg (r-1)=Complex.arg (1-r)-Real.pi := by
    rw [show 1-r= -(r-1) by ring,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hi)]
    ring
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.log_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero]
    exact congrArg Real.log (norm_sub_rev r 1)
  · simpa only [Complex.sub_im,Complex.log_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] using ha

theorem actual_ray_phase {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) :
    exteriorRayPoint A 0 σ t=NegativeRadialJost.phase (rayRho A σ t)+
      ((σ*Real.pi:ℝ):ℂ)*Complex.I := by
  have hi := actual_ray_rho_im_sign hA hσ ht
  rw [←(ray_inverse hA σ t).2]
  unfold exteriorComplexTortoise NegativeRadialJost.phase
  rcases hσ with rfl|rfl
  · simp only [one_mul] at hi ⊢
    rw [radial_log_upper hi]
    ring
  · have hneg : (rayRho A (-1) t).im<0 := by simpa using hi
    rw [radial_log_lower hneg]
    push_cast
    ring

noncomputable def bankFactor (N : ℕ) (σ : ℝ) : ℂ :=
  Complex.exp (((N:ℂ)/2)*((σ*Real.pi:ℝ):ℂ)*Complex.I)

theorem bank_factor_nonzero (N : ℕ) (σ : ℝ) : bankFactor N σ≠0 := Complex.exp_ne_zero _

theorem bank_factor_norm (N : ℕ) (σ : ℝ) : ‖bankFactor N σ‖=1 := by
  rw [bankFactor,Complex.norm_exp]
  have hh : (((N:ℂ)/2)*((σ*Real.pi:ℝ):ℂ)*Complex.I).re=0 := by
    simp [Complex.mul_re,Complex.div_re]
  rw [hh,Real.exp_zero]

theorem actual_ray_exponential_phase (N : ℕ) {A σ t : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) :
    Complex.exp (((N:ℂ)/2)*exteriorRayPoint A 0 σ t)=
      Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (rayRho A σ t))*bankFactor N σ := by
  rw [actual_ray_phase hA hσ ht,mul_add,Complex.exp_add]
  congr 1
  unfold bankFactor
  congr 1
  ring

theorem actual_normalization_dictionary (N : ℕ) {A σ t : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) (v : ℂ) :
    bankFactor N σ*v/Complex.exp (((N:ℂ)/2)*exteriorRayPoint A 0 σ t)=
      v/Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (rayRho A σ t)) := by
  rw [actual_ray_exponential_phase N hA hσ ht]
  field_simp [bank_factor_nonzero N σ]
  ring

end RWZ.NegativeRadialBank
