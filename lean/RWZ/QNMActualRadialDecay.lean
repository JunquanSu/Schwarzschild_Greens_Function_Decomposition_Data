import RWZ.QNMActualRadialModes

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

theorem disk_real_negative {a R : ℝ} {s : ℂ} (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    s.re≤-R/2 := by
  have hh := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
  rw [Complex.add_re,Complex.ofReal_re] at hh
  linarith [abs_le.mp hh]

/-- An actual incoming coefficient can be order one, but its normalized
fixed-positive-X contribution has this vanishing exponential factor. -/
theorem disk_incoming_decay {a R X : ℝ} {s : ℂ} (hR : 0<R) (hX : 0<X)
    (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖Complex.exp (2*s*(X:ℂ))‖≤1/(R*X) := by
  have hre := disk_real_negative haR hs
  have hRX : 0<R*X := mul_pos hR hX
  have hl : R*X≤Real.exp (R*X) := by linarith [Real.add_one_le_exp (R*X)]
  calc
    _ ≤ Real.exp (-(R*X)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_right hre hX.le]
    _ = 1/Real.exp (R*X) := by rw [Real.exp_neg,one_div]
    _ ≤ _ := one_div_le_one_div_of_le hRX hl

theorem inverse_radius_sqrt {R : ℝ} (hR : 1≤R) : 1/R≤1/sqrt R := by
  have hRp : 0<R := by linarith
  have hs : 1≤sqrt R := by simpa using sqrt_le_sqrt hR
  have hsR : sqrt R≤R := by nlinarith [sq_sqrt hRp.le]
  exact one_div_le_one_div_of_le (sqrt_pos.mpr hRp) hsR

theorem incoming_coefficient_bound {C R a : ℝ} {s F : ℂ} (hC : 0≤C) (hR : 1≤R)
    (hs : ‖s+(R:ℂ)‖≤a)
    (hF : ‖F-2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ))))‖≤C/sqrt R) :
    ‖F‖≤C+2*Real.exp (2*Real.pi*a) := by
  have hsqrt : 1≤sqrt R := by simpa using sqrt_le_sqrt hR
  have hCR : C/sqrt R≤C := div_le_self hC hsqrt
  have he := ExteriorCriticalReturn.return_incoming_phase_bound hs
  have hf := norm_add_le (F-2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ)))))
    (2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ)))))
  rw [sub_add_cancel] at hf
  simp only [norm_mul,Complex.norm_ofNat,norm_I,mul_one] at hf
  linarith

/-- Pure algebra/geometry consumer of the actual A/B estimates. It does
not posit a radial state estimate; the actual source provides A and B. -/
theorem free_model_error (ell : ℕ) {a R B X C : ℝ} {s : ℂ}
    (hC : 0≤C) (hR : 1≤R) (hX : 0<X) (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hA : ‖ExteriorCriticalReturn.outgoingPlane ell a R B s-1‖≤C/sqrt R)
    (hB : ‖ExteriorCriticalReturn.incomingPlane ell a R B s-
      2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ))))‖≤C/sqrt R) :
    ‖freeModel ell a R B s X-(1,-1)‖≤(C+(C+2*Real.exp (2*Real.pi*a))/X)/sqrt R := by
  have hRp : 0<R := by linarith
  let E := C+2*Real.exp (2*Real.pi*a)
  have hE : 0≤E := by dsimp [E]; positivity
  have hb := incoming_coefficient_bound hC hR hs hB
  have hp := disk_incoming_decay hRp hX haR hs
  have hi : ‖ExteriorCriticalReturn.incomingPlane ell a R B s*Complex.exp (2*s*(X:ℂ))‖≤(E/X)/sqrt R := by
    rw [norm_mul]
    calc
      _ ≤ E*(1/(R*X)) := mul_le_mul hb hp (norm_nonneg _) hE
      _ = (E/X)*(1/R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (inverse_radius_sqrt hR) (div_nonneg hE hX.le)).trans_eq (by ring)
  have heq : freeModel ell a R B s X-(1,-1)=
      ((ExteriorCriticalReturn.outgoingPlane ell a R B s-1)+
         ExteriorCriticalReturn.incomingPlane ell a R B s*Complex.exp (2*s*(X:ℂ)),
       -(ExteriorCriticalReturn.outgoingPlane ell a R B s-1)+
         ExteriorCriticalReturn.incomingPlane ell a R B s*Complex.exp (2*s*(X:ℂ))) := by
    apply Prod.ext <;> simp only [freeModel,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [heq,Prod.norm_def]
  apply max_le
  · exact (norm_add_le _ _).trans ((add_le_add hA hi).trans_eq (by dsimp [E]; ring))
  · exact (norm_add_le _ _).trans ((add_le_add (by simpa only [norm_neg] using hA) hi).trans_eq
      (by dsimp [E]; ring))

end RWZ.QNMActualRadial
