import RWZ.RetardedInverseWeakFrequency
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact-test angular Fourier normalization and integration by parts.
The angular convention is exp(-i xi T), with inverse factor 1/(2pi). -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory Real
open scoped Topology FourierTransform

noncomputable def angularFT (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  𝓕 f (ξ/(2*Real.pi))

theorem angularFT_integral (f : ℝ → ℂ) (ξ : ℝ) :
    angularFT f ξ = ∫ T : ℝ, Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*f T := by
  unfold angularFT
  rw [fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with T
  simp only [smul_eq_mul]
  congr 2
  have hr : -2*Real.pi*T*(ξ/(2*Real.pi)) = -ξ*T := by
    field_simp
    ring
  rw [hr]
  push_cast
  ring

/-- Compact C1 tests supply every IBP integrability input. -/
theorem exponential_test_deriv (s : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (∫ T : ℝ, Complex.exp (s*(T:ℂ))*deriv f T) =
      -s*(∫ T : ℝ, Complex.exp (s*(T:ℂ))*f T) := by
  have hc : Continuous (fun T : ℝ => Complex.exp (s*(T:ℂ))) := by fun_prop
  have hfd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have h1 : Integrable (fun T : ℝ => Complex.exp (s*(T:ℂ))*deriv f T) :=
    (hc.mul hfd).integrable_of_hasCompactSupport hfc.deriv.mul_left
  have h2 : Integrable (fun T : ℝ => (s*Complex.exp (s*(T:ℂ)))*f T) :=
    ((continuous_const.mul hc).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have h3 : Integrable (fun T : ℝ => Complex.exp (s*(T:ℂ))*f T) :=
    (hc.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hdexp (T : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (s*(t:ℂ)))
      (s*Complex.exp (s*(T:ℂ))) T := by
    convert complex_horizon_exp_derivative s T using 1
    ring
  have hb := integral_mul_deriv_eq_deriv_mul_of_integrable
    hdexp
    (fun T : ℝ => (hf.differentiable (by norm_num) T).hasDerivAt) h1 h2 h3
  calc
    _ = -∫ T : ℝ, (s*Complex.exp (s*(T:ℂ)))*f T := hb
    _ = _ := by
      simp only [mul_assoc]
      rw [integral_const_mul]
      ring

theorem angularFT_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (ξ : ℝ) :
    angularFT (deriv f) ξ = Complex.I*(ξ:ℂ)*angularFT f ξ := by
  rw [angularFT_integral,angularFT_integral]
  have hb := exponential_test_deriv (-Complex.I*(ξ:ℂ)) hf hfc
  simp only [mul_assoc] at hb
  simpa only [neg_mul,neg_neg,mul_assoc] using hb

theorem angularFT_second {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (ξ : ℝ) :
    angularFT (deriv (deriv f)) ξ = -(ξ:ℂ)^2 * angularFT f ξ := by
  rw [angularFT_deriv (test_first f hf) hfc.deriv,
    angularFT_deriv (hf.of_le (by norm_num)) hfc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Frequency decay is derived by compact IBP, not a test-space integrability premise. -/
theorem angularFT_decay {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∀ ξ : ℝ, ‖angularFT f ξ‖ ≤
      (∫ T : ℝ, ‖f T - deriv (deriv f) T‖)/(1+ξ^2) := by
  let g : ℝ → ℂ := fun T => f T - deriv (deriv f) T
  have hgc : Continuous g := hf.continuous.sub
    ((test_first f hf).continuous_deriv (by norm_num))
  have hgs : HasCompactSupport g := by
    simpa only [g,sub_eq_add_neg] using hfc.add (hfc.deriv.deriv.neg')
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  intro ξ
  have hsub : angularFT g ξ = (1+(ξ:ℂ)^2)*angularFT f ξ := by
    rw [angularFT_integral]
    have h1 : Integrable (fun T : ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*f T) :=
      ((by fun_prop : Continuous (fun T : ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ)))).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have h2 : Integrable (fun T : ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*deriv (deriv f) T) :=
      ((by fun_prop : Continuous (fun T : ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ)))).mul
        ((test_first f hf).continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hfc.deriv.deriv.mul_left
    simp_rw [g,mul_sub]
    rw [integral_sub h1 h2,←angularFT_integral,←angularFT_integral,angularFT_second hf hfc]
    ring
  have hb : ‖angularFT g ξ‖ ≤ ∫ T : ℝ, ‖g T‖ := by
    rw [angularFT_integral]
    calc
      _ ≤ ∫ T : ℝ, ‖Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*g T‖ := norm_integral_le_integral_norm _
      _ = _ := by simp only [norm_mul,fourier_norm,Complex.ofReal_im,zero_mul,Real.exp_zero,one_mul]
  rw [hsub,norm_mul] at hb
  have hn : ‖(1+(ξ:ℂ)^2)‖ = 1+ξ^2 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_pow,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hn] at hb
  exact (le_div_iff₀ (by positivity : 0<1+ξ^2)).mpr (by simpa only [mul_comm] using hb)

theorem angularFT_majorant {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0≤C ∧ ∀ ξ : ℝ, ‖angularFT f ξ‖ ≤ C/(1+ξ^2) :=
  ⟨_, integral_nonneg (fun _T => norm_nonneg _), angularFT_decay hf hfc⟩

theorem angularFT_continuous {f : ℝ → ℂ} (hfi : Integrable f) : Continuous (angularFT f) := by
  have he : angularFT f = fun ξ : ℝ => ∫ T : ℝ,
      Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*f T := funext (angularFT_integral f)
  rw [he]
  apply continuous_of_dominated (bound := fun T : ℝ => ‖f T‖)
  · intro ξ
    exact (by fun_prop : Continuous (fun T : ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ)))).aestronglyMeasurable.mul hfi.aestronglyMeasurable
  · intro ξ
    exact Eventually.of_forall (fun T => by
      simp only [norm_mul,fourier_norm,Complex.ofReal_im,zero_mul,Real.exp_zero,one_mul,le_refl])
  · exact hfi.norm
  · exact Eventually.of_forall (fun T => by fun_prop)

/-- Compact C² tests have integrable angular Fourier transforms. -/
theorem angularFT_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : Integrable (angularFT f) := by
  obtain ⟨C,_hC,hb⟩ := angularFT_majorant hf hfc
  have hi : Integrable (fun ξ : ℝ => C/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  exact hi.mono' (angularFT_continuous (hf.continuous.integrable_of_hasCompactSupport hfc)).aestronglyMeasurable
    (Eventually.of_forall hb)

/-- Exact 1/(2pi) Dirac normalization, with integrability derived from C_c². -/
theorem angularFT_mean {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, angularFT f ξ) = f 0 := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hang := angularFT_integrable hf hfc
  have hFour : Integrable (𝓕 f) :=
    (integrable_comp_div_iff (𝓕 f) (by positivity : (2*Real.pi:ℝ)≠0)).mp hang
  have hinv := congrFun (hf.continuous.fourier_inversion hfi hFour) 0
  rw [fourierIntegralInv_eq'] at hinv
  have hm : (∫ ξ : ℝ, (𝓕 f) ξ) = f 0 := by
    simpa only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] using hinv
  have hs : (∫ ξ : ℝ, angularFT f ξ) = (2*Real.pi:ℂ)*f 0 := by
    unfold angularFT
    rw [Measure.integral_comp_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),hm]
    simp only [Complex.real_smul]
    push_cast
    rfl
  rw [hs]
  have hd : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)
  field_simp


/-- Full angular Fourier inversion for compact C² tests, at every real T. -/
theorem angularFT_inversion {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (T : ℝ) :
    (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*angularFT f ξ) = f T := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hang := angularFT_integrable hf hfc
  have hFour : Integrable (𝓕 f) :=
    (integrable_comp_div_iff (𝓕 f) (by positivity : (2*Real.pi:ℝ)≠0)).mp hang
  have hinv := congrFun (hf.continuous.fourier_inversion hfi hFour) T
  rw [fourierIntegralInv_eq'] at hinv
  let H : ℝ → ℂ := fun ξ => Complex.exp (((2*Real.pi*ξ*T:ℝ):ℂ)*Complex.I)*(𝓕 f) ξ
  have hm : (∫ ξ : ℝ, H ξ) = f T := by
    have hr (ξ : ℝ) : @inner ℝ ℝ _ ξ T = ξ*T := by
      change T*ξ = ξ*T
      ring
    simpa only [H,hr,mul_assoc,smul_eq_mul] using hinv
  have he : (fun ξ : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*angularFT f ξ) =
      (fun ξ : ℝ => H (ξ/(2*Real.pi))) := by
    funext ξ
    dsimp only [H,angularFT]
    congr 2
    have hr : 2*Real.pi*(ξ/(2*Real.pi))*T = ξ*T := by field_simp
    rw [hr]
    push_cast
    ring
  rw [he,Measure.integral_comp_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),hm]
  simp only [Complex.real_smul]
  push_cast
  have hd : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show (2*Real.pi:ℝ)≠0 by positivity)
  field_simp


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.angularFT_majorant
