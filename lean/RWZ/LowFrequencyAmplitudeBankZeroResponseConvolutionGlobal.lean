import RWZ.LowFrequencyAmplitudeBankZeroResponseConvolution
import RWZ.LowFrequencyAmplitudeBankZeroResponseFubini

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology Interval

/-- Actual full-line kernel resolvent identity. Compact ordering removes
the artificial nonphysical half of the reflected line. The integral is
genuinely Bochner L1 by the two derived actual column majorants. -/
theorem low_frequency_amplitude_zero_response_convolution (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (X u : ℝ) :
    Integrable (fun a => lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X a*
      lowFrequencyAmplitudeZeroResponseInteraction ell A σ a u) ∧
    lowFrequencyAmplitudeZeroResponseInteraction ell A σ X u=
      lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u+
        ∫ a,lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X a*
          lowFrequencyAmplitudeZeroResponseInteraction ell A σ a u := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  obtain ⟨D,hD,L,hL⟩ := low_frequency_amplitude_zero_response_ordered_kernel ell hell hA hσ
  have hi : Integrable (fun a => K.kernel X a*L.kernel a u) := by
    apply (((low_frequency_amplitude_vertical_weight_integrable C).norm).mul_const ‖lowFrequencyAmplitudeVerticalWeight D u‖).mono'
      (((K.row X).mul (L.column u)).aestronglyMeasurable)
    exact Eventually.of_forall (fun a => by
      rw [norm_mul]
      exact mul_le_mul (K.bound X a) (L.bound a u) (norm_nonneg _) (norm_nonneg _))
  rw [hK,hL] at hi
  refine ⟨hi,?_⟩
  let t := max (-X) 0
  let y := -u
  let f := fun a : ℝ => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t a*
    lowFrequencyAmplitudeVerticalR ell 0 A σ a*lowFrequencyAmplitudeZeroResponseKernel ell A σ (max a 0) y
  have ht : 0≤t := le_max_right _ _
  have hraw : (∫ a,lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X a*
      lowFrequencyAmplitudeZeroResponseInteraction ell A σ a u)=∫ a,f a := by
    calc
      _ = ∫ a,f (-a) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun a => by
          dsimp [lowFrequencyAmplitudeVerticalInteraction,lowFrequencyAmplitudeZeroResponseInteraction,f,t,y]
          ring)
      _ = _ := integral_neg_eq_self f volume
  have hI : lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u=
      -lowFrequencyAmplitudeVerticalKernel ell 0 A σ t y*lowFrequencyAmplitudeVerticalR ell 0 A σ y := rfl
  have hJ : lowFrequencyAmplitudeZeroResponseInteraction ell A σ X u=
      -lowFrequencyAmplitudeZeroResponseKernel ell A σ t y := rfl
  by_cases hyt : y≤t
  · have hz (a : ℝ) : f a=0 := by
      by_cases ha : a≤t
      · simp only [f,low_frequency_amplitude_vertical_kernel_zero ell 0 A σ ha,zero_mul]
      · have hat : t≤a := (lt_of_not_ge ha).le
        have ha0 : 0≤a := ht.trans hat
        simp only [f,max_eq_left ha0,
          low_frequency_amplitude_zero_response_kernel_zero ell A σ (hyt.trans hat),mul_zero]
    rw [hI,hJ,low_frequency_amplitude_vertical_kernel_zero ell 0 A σ hyt,
      low_frequency_amplitude_zero_response_kernel_zero ell A σ hyt,hraw]
    simp only [neg_zero,zero_mul,add_zero,hz,integral_zero]
  · have hty : t≤y := (lt_of_not_ge hyt).le
    have hzero (a : ℝ) (ha : a∉Ioc t y) : f a=0 := by
      by_cases hat : a≤t
      · simp only [f,low_frequency_amplitude_vertical_kernel_zero ell 0 A σ hat,zero_mul]
      · have hta : t<a := lt_of_not_ge hat
        have hay : y<a := lt_of_not_ge (fun h => ha ⟨hta,h⟩)
        have ha0 : 0≤a := ht.trans hta.le
        simp only [f,max_eq_left ha0,
          low_frequency_amplitude_zero_response_kernel_zero ell A σ hay.le,mul_zero]
    have hset : (∫ a in Ioc t y,f a)=∫ a,f a := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    have hfinite : (∫ a,f a)=∫ a in t..y,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t a*
        lowFrequencyAmplitudeVerticalR ell 0 A σ a*lowFrequencyAmplitudeZeroResponseKernel ell A σ a y := by
      rw [←hset,intervalIntegral.integral_of_le hty]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      dsimp only [f]
      rw [max_eq_left (ht.trans ha.1.le)]
    have hf := (low_frequency_amplitude_zero_response_finite_convolution ell hell (σ:=σ) hA hσ hty).2
    rw [hI,hJ,hraw,hfinite]
    linear_combination -hf

end RWZ
