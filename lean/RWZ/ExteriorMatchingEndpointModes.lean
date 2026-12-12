import RWZ.ExteriorMatchingEndpointMass

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def plusMode (k : ℂ) (q p : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-k*(t:ℂ))*(q t+p t)
noncomputable def minusMode (k : ℂ) (q p : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (k*(t:ℂ))*(q t-p t)

/-- Exact reciprocal free modes of the actual two-row system. The
large imaginary part of k cancels before taking any norm. -/
theorem plus_mode_derivative {k : ℂ} {w q p : ℝ → ℂ} {t : ℝ}
    (hq : HasDerivAt q (k*p t) t) (hp : HasDerivAt p (k*q t+w t*q t) t) :
    HasDerivAt (plusMode k q p) (Complex.exp (-k*(t:ℂ))*w t*q t) t := by
  have he := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-k)).cexp).mul (hq.add hp)
  convert he using 1
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one]
  ring

theorem minus_mode_derivative {k : ℂ} {w q p : ℝ → ℂ} {t : ℝ}
    (hq : HasDerivAt q (k*p t) t) (hp : HasDerivAt p (k*q t+w t*q t) t) :
    HasDerivAt (minusMode k q p) (-Complex.exp (k*(t:ℂ))*w t*q t) t := by
  have he := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k).cexp).mul (hq.sub hp)
  convert he using 1
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one]
  ring

theorem plus_mode_integral {k : ℂ} {w q p : ℝ → ℂ} (hw : Continuous w)
    (hq : ∀ t, HasDerivAt q (k*p t) t) (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t) (T : ℝ) :
    plusMode k q p T = q 0+p 0+∫ t in (0:ℝ)..T, Complex.exp (-k*(t:ℂ))*w t*q t := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have hc : Continuous (fun t : ℝ => Complex.exp (-k*(t:ℂ))*w t*q t) :=
    ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (-k*(t:ℂ)))).mul hw).mul hqc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => plus_mode_derivative (hq t) (hp t)) (hc.intervalIntegrable 0 T)
  simp only [plusMode,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at he ⊢
  linear_combination -he

theorem minus_mode_integral {k : ℂ} {w q p : ℝ → ℂ} (hw : Continuous w)
    (hq : ∀ t, HasDerivAt q (k*p t) t) (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t) (T : ℝ) :
    minusMode k q p T = q 0-p 0-∫ t in (0:ℝ)..T, Complex.exp (k*(t:ℂ))*w t*q t := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have hc : Continuous (fun t : ℝ => -Complex.exp (k*(t:ℂ))*w t*q t) :=
    ((by fun_prop : Continuous (fun t : ℝ => -Complex.exp (k*(t:ℂ)))).mul hw).mul hqc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => minus_mode_derivative (hq t) (hp t)) (hc.intervalIntegrable 0 T)
  simp only [minusMode,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at he ⊢
  have hneg : (∫ t in (0:ℝ)..T, -Complex.exp (k*(t:ℂ))*w t*q t) =
      -(∫ t in (0:ℝ)..T, Complex.exp (k*(t:ℂ))*w t*q t) := by
    simp only [neg_mul,intervalIntegral.integral_neg]
  rw [hneg] at he
  linear_combination -he

end RWZ.ExteriorMatchingEndpoint
