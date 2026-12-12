import RWZ.RetardedInverseWeakFourier
import RWZ.RetardedInverseControls
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact free retarded representative and its Fourier-Laplace transform.
The assigned front point is a measure-zero convention, not an equality-front claim. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory RetardedInverse Real
open scoped Topology ContDiff FourierTransform

noncomputable def freeTime (d T : ℝ) : ℂ := if d<T then -1/2 else 0

noncomputable def freeWeighted (c d T : ℝ) : ℂ :=
  Complex.exp (-(c:ℂ)*(T:ℂ))*freeTime d T

theorem freeTime_indicator (d : ℝ) :
    freeTime d = (Ioi d).indicator (fun _ => (-1/2:ℂ)) := by
  funext T
  simp only [freeTime,mem_Ioi,indicator_apply]

theorem freeWeighted_measurable (c d : ℝ) : Measurable (freeWeighted c d) := by
  unfold freeWeighted
  exact (by fun_prop : Continuous (fun T : ℝ => Complex.exp (-(c:ℂ)*(T:ℂ)))).measurable.mul
    (by rw [freeTime_indicator];exact measurable_const.indicator measurableSet_Ioi)

theorem freeWeighted_integrable (c : ℝ) (hc : 0<c) (d : ℝ) :
    Integrable (freeWeighted c d) := by
  have hi : IntegrableOn (fun T : ℝ => Complex.exp (-(c:ℂ)*(T:ℂ))) (Ioi d) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hc) d
  have he : freeWeighted c d = (Ioi d).indicator
      (fun T : ℝ => Complex.exp (-(c:ℂ)*(T:ℂ))*(-1/2:ℂ)) := by
    funext T
    rw [freeWeighted,freeTime_indicator]
    by_cases hT : T ∈ Ioi d <;> simp [hT]
  rw [he]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (hi.mul_const _)

/-- The sign is NEGATIVE: the free retarded step transforms to the radial +source resolvent. -/
theorem freeWeighted_forward (c : ℝ) (hc : 0<c) (d ξ : ℝ) :
    (∫ T : ℝ, Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*freeWeighted c d T) =
      -Complex.exp (-lineS c ξ*(d:ℂ))/(2*lineS c ξ) := by
  have he : (fun T : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*freeWeighted c d T) =
      (Ioi d).indicator (fun T : ℝ => (-1/2:ℂ)*Complex.exp (-lineS c ξ*(T:ℂ))) := by
    funext T
    unfold freeWeighted freeTime
    by_cases hT : d<T
    · simp only [if_pos hT,indicator_apply,mem_Ioi,if_pos hT]
      calc
        _ = (-1/2:ℂ)*(Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*Complex.exp (-(c:ℂ)*(T:ℂ))) := by ring
        _ = _ := by rw [←Complex.exp_add];congr 2;unfold lineS;ring
    · simp only [if_neg hT,indicator_apply,mem_Ioi,if_neg hT,mul_zero]
  rw [he,integral_indicator measurableSet_Ioi,integral_const_mul]
  rw [integral_exp_mul_complex_Ioi (by simp only [Complex.neg_re,lineS_re];linarith)]
  ring

theorem freeKernel_line (c : ℝ) (ξ X Y : ℝ) :
    freeKernel (Complex.I*lineS c ξ) X Y =
      -Complex.exp (-lineS c ξ*((|X-Y|:ℝ):ℂ))/(2*lineS c ξ) := by
  have he : Complex.I*(Complex.I*lineS c ξ) = -lineS c ξ := by
    calc
      _ = Complex.I^2*lineS c ξ := by ring
      _ = _ := by rw [Complex.I_sq];ring
  have hd : 2*Complex.I*(Complex.I*lineS c ξ) = -(2*lineS c ξ) := by
    calc
      _ = 2*(Complex.I*(Complex.I*lineS c ξ)) := by ring
      _ = _ := by rw [he];ring
  unfold freeKernel
  rw [he,hd,div_neg]
  ring

theorem positive_phase_norm (ξ T : ℝ) :
    ‖Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

/-- Exact free retarded-step pairing, with the actual angular 1/(2pi) normalization. -/
theorem free_time_pairing (c : ℝ) (hc : 0<c) (d : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ T : ℝ, freeTime d T*f T) = (1/(2*Real.pi:ℂ)) *
      ∫ ξ : ℝ, (-Complex.exp (-lineS c ξ*(d:ℂ))/(2*lineS c ξ))*
        angularFT (fun T : ℝ => Complex.exp ((c:ℂ)*(T:ℂ))*f T) ξ := by
  let ψ : ℝ → ℂ := fun T => Complex.exp ((c:ℂ)*(T:ℂ))*f T
  have hw : ContDiff ℝ 2 (fun T : ℝ => Complex.exp ((c:ℂ)*(T:ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hψ : ContDiff ℝ 2 ψ := hw.mul hf
  have hψc : HasCompactSupport ψ := hfc.mul_left
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hft := angularFT_integrable hψ hψc
  have hfw := freeWeighted_integrable c hc d
  let H : ℝ×ℝ → ℂ := fun P => Complex.exp (Complex.I*(P.1:ℂ)*(P.2:ℂ))*
    freeWeighted c d P.2*angularFT ψ P.1
  have hphase : Continuous (fun P : ℝ×ℝ => Complex.exp (Complex.I*(P.1:ℂ)*(P.2:ℂ))) := by fun_prop
  have hm : Measurable H := (hphase.measurable.mul
    ((freeWeighted_measurable c d).comp measurable_snd)).mul
      ((angularFT_continuous hψi).measurable.comp measurable_fst)
  have hmajor : Integrable (fun P : ℝ×ℝ => ‖angularFT ψ P.1‖*‖freeWeighted c d P.2‖)
      (volume.prod volume) := hft.norm.mul_prod hfw.norm
  have hi : Integrable H (volume.prod volume) := by
    apply hmajor.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun P => by
      simp only [H,norm_mul,positive_phase_norm,one_mul]
      exact le_of_eq (mul_comm _ _))
  have hswap : (∫ ξ : ℝ, (-Complex.exp (-lineS c ξ*(d:ℂ))/(2*lineS c ξ))*angularFT ψ ξ) =
      ∫ T : ℝ, freeWeighted c d T*(∫ ξ : ℝ, Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*angularFT ψ ξ) := by
    calc
      _ = ∫ ξ : ℝ, ∫ T : ℝ, H (ξ,T) := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        rw [←freeWeighted_forward c hc d ξ,←integral_mul_const]
      _ = ∫ T : ℝ, ∫ ξ : ℝ, H (ξ,T) :=
        integral_integral_swap (f := fun ξ T => H (ξ,T)) hi
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with T
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun ξ => by dsimp [H];ring)
  have hpoint (T : ℝ) : freeWeighted c d T*ψ T = freeTime d T*f T := by
    calc
      _ = (Complex.exp (-(c:ℂ)*(T:ℂ))*Complex.exp ((c:ℂ)*(T:ℂ)))*(freeTime d T*f T) := by dsimp [freeWeighted,ψ];ring
      _ = _ := by rw [←Complex.exp_add];simp only [neg_mul,neg_add_cancel,Complex.exp_zero,one_mul]
  calc
    _ = ∫ T : ℝ, freeWeighted c d T*ψ T := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun T => (hpoint T).symm)
    _ = ∫ T : ℝ, freeWeighted c d T*((1/(2*Real.pi:ℂ))*
        (∫ ξ : ℝ, Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*angularFT ψ ξ)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun T => congrArg (fun z : ℂ => freeWeighted c d T*z)
        (angularFT_inversion hψ hψc T).symm)
    _ = (1/(2*Real.pi:ℂ))*(∫ T : ℝ, freeWeighted c d T*
        (∫ ξ : ℝ, Complex.exp (Complex.I*(ξ:ℂ)*(T:ℂ))*angularFT ψ ξ)) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun T => by ring)
    _ = _ := by rw [hswap]


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.freeWeighted_forward
