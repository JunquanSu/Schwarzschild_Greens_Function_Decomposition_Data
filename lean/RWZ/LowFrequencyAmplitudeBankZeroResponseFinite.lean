import RWZ.LowFrequencyAmplitudeBankZeroResponseFrame

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology Interval

theorem low_frequency_amplitude_zero_response_M_dictionary (ell : ℕ) (A σ t : ℝ) :
    lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)=
      lowFrequencyAmplitudeVerticalM ell 0 A σ t := by
  simp only [lowFrequencyAmplitudeZeroResponseM,lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero]

theorem low_frequency_amplitude_zero_response_column_terminal (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (B : ℝ) :
    lowFrequencyAmplitudeZeroResponseColumn ell A σ B B=0 ∧
      lowFrequencyAmplitudeZeroResponseFlux ell A σ B B=
        -speed σ*lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ B) := by
  have hZ : 0<(exteriorRayPoint A 0 σ B).re := by simpa [exterior_ray_re] using hA
  refine ⟨?_,?_⟩
  · rw [lowFrequencyAmplitudeZeroResponseColumn,low_frequency_amplitude_zero_response_green_diagonal,zero_div]
  · rw [lowFrequencyAmplitudeZeroResponseFlux,
      low_frequency_amplitude_zero_response_green_terminal_first ell hell hZ,
      low_frequency_amplitude_zero_response_green_diagonal]
    ring

/-- Actual finite Volterra identity of the zero physical propagation
column. The genuine finite integral and its terminal flux are derived;
the kernel is the SAME corrected-reference kernel used by actual S0. -/
theorem low_frequency_amplitude_zero_response_column_finite (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) {t B : ℝ} (htB : t≤B) :
    lowFrequencyAmplitudeZeroResponseColumn ell A σ B B-
      lowFrequencyAmplitudeZeroResponseFlux ell A σ B B*
        (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ B-lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t)-
      lowFrequencyAmplitudeZeroResponseColumn ell A σ B t=
      ∫ u in t..B,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseColumn ell A σ B u := by
  let E := lowFrequencyAmplitudeZeroResponseColumn ell A σ B
  let G := lowFrequencyAmplitudeZeroResponseFlux ell A σ B
  let M := fun u => lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)
  let P := lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ
  let R := lowFrequencyAmplitudeVerticalR ell 0 A σ
  have hM (u : ℝ) : M u=lowFrequencyAmplitudeVerticalM ell 0 A σ u :=
    low_frequency_amplitude_zero_response_M_dictionary ell A σ u
  have hsys (u : ℝ) := low_frequency_amplitude_zero_response_column_system ell hell (σ:=σ) hA B u
  have hP (u : ℝ) : HasDerivAt P (((M u)^2)⁻¹) u := by
    rw [hM u]
    exact low_frequency_amplitude_zero_primitive_derivative ell hA u
  have hg (u : ℝ) : HasDerivAt (fun w => E w-G w*(P w-P t))
      (R u*M u^2*E u*(P u-P t)) u := by
    apply ((hsys u).1.sub ((hsys u).2.mul ((hP u).sub_const (P t)))).congr_deriv
    change G u/(M u)^2-((-R u*M u^2*E u)*(P u-P t)+G u*((M u)^2)⁻¹)=_
    ring
  have hcM : Continuous M := by
    apply (low_frequency_amplitude_vertical_M_continuous ell 0 (σ:=σ) hA).congr
    exact fun u => (hM u).symm
  have hcE : Continuous E := continuous_iff_continuousAt.mpr (fun u => (hsys u).1.continuousAt)
  have hcP : Continuous P := low_frequency_amplitude_vertical_zero_primitive_continuous ell (σ:=σ) hA
  have hcR : Continuous R := low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA
  have hi : IntervalIntegrable (fun u => R u*M u^2*E u*(P u-P t)) volume t B :=
    (((hcR.mul (hcM.pow 2)).mul hcE).mul (hcP.sub continuous_const)).intervalIntegrable t B
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) hi
  have he : (∫ u in t..B,R u*M u^2*E u*(P u-P t))=
      ∫ u in t..B,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*R u*E u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [low_frequency_amplitude_vertical_zero_kernel_primitive ell (σ:=σ) hA t u,max_eq_right hu.1,←hM u]
    change R u*M u^2*E u*(P u-P t)=M u^2*(P u-P t)*R u*E u
    ring
  rw [he] at hf
  simpa only [sub_self,mul_zero,sub_zero] using hf.symm

theorem low_frequency_amplitude_zero_response_column_integrable (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (t B : ℝ) :
    IntervalIntegrable (fun u => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseColumn ell A σ B u) volume t B := by
  have hK := (low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA).1 t
  have hR := low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA
  have hE : Continuous (lowFrequencyAmplitudeZeroResponseColumn ell A σ B) :=
    continuous_iff_continuousAt.mpr (fun u =>
      (low_frequency_amplitude_zero_response_column_system ell hell (σ:=σ) hA B u).1.continuousAt)
  exact ((hK.mul hR).mul hE).intervalIntegrable t B

end RWZ
