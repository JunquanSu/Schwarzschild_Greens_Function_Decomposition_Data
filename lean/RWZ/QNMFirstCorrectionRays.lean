import RWZ.QNMFirstCorrectionIntegral
import RWZ.BesselPerturbationOrigin
import RWZ.BesselUnitConnection

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem sqrt_upper_phase : besselSecondSqrt I=((sqrt 2/2:ℝ):ℂ)*(1+I) := by
  unfold besselSecondSqrt
  have he : Complex.log I/2=((π/4:ℝ):ℂ)*I := by rw [Complex.log_I];push_cast;ring
  rw [he]
  apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,Real.cos_pi_div_four,Real.sin_pi_div_four]

theorem sqrt_lower_phase : besselSecondSqrt (-I)=((sqrt 2/2:ℝ):ℂ)*(1-I) := by
  unfold besselSecondSqrt
  have he : Complex.log (-I)/2=-((π/4:ℝ):ℂ)*I := by rw [Complex.log_neg_I];push_cast;ring
  rw [he]
  apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,Real.cos_neg,Real.sin_neg,
    Real.cos_pi_div_four,Real.sin_pi_div_four]

theorem sqrt_ray_inverse_sum : (besselSecondSqrt I)⁻¹+(besselSecondSqrt (-I))⁻¹=(sqrt 2:ℂ) := by
  have hs : (sqrt 2:ℂ)^2=2 := by exact_mod_cast (sq_sqrt (by norm_num : (0:ℝ)≤2))
  have hn : (sqrt 2:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hp : besselSecondSqrt I*besselSecondSqrt (-I)=1 := by
    rw [sqrt_upper_phase,sqrt_lower_phase]
    calc
      _=(sqrt 2:ℂ)^2/2 := by push_cast;ring_nf;simp [I_sq];ring
      _=1 := by rw [hs];norm_num
  have hi : (besselSecondSqrt I)⁻¹=besselSecondSqrt (-I) := inv_eq_of_mul_eq_one_right hp
  have hj : (besselSecondSqrt (-I))⁻¹=besselSecondSqrt I := inv_eq_of_mul_eq_one_right (by simpa only [mul_comm] using hp)
  rw [hi,hj,sqrt_upper_phase,sqrt_lower_phase]
  push_cast
  ring

/-- Actual normalized regular-column square. No fitted I1 unit at infinity. -/
noncomputable def regularSquareKernel (z : ℂ) : ℂ :=
  (besselSecondScaledRegularState z)^2/(besselSecondSqrt z)^3

theorem regular_square_kernel {z : ℂ} (_hz : z∈Complex.slitPlane) :
    regularSquareKernel z=(2*(π:ℂ))*(besselI1 z)^2/besselSecondSqrt z := by
  have hn : besselSecondSqrt z≠0 := Complex.exp_ne_zero _
  unfold regularSquareKernel besselSecondScaledRegularState besselSecondRegularState
  have hc := bessel_unit_connection_constant_sq
  field_simp [hn]
  linear_combination 4*(besselSecondSqrt z)^3*(besselI1 z)^2*hc

theorem regular_square_upper {y : ℝ} (hy : 0<y) :
    regularSquareKernel (I*(y:ℂ))=
      (-(2*(π:ℂ))/(besselSecondSqrt I))*(jOneDensity y:ℂ) := by
  have hz : I*(y:ℂ)∈Complex.slitPlane := Or.inr (by simpa using hy.ne')
  have hr := bessel_perturbation_sqrt_ray true hy
  simp only [besselBoundsDirection,if_true] at hr
  rw [regular_square_kernel hz,iOne_jOne,hr]
  unfold jOneDensity
  push_cast
  have hn : (sqrt y:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hy).ne'
  have hs : besselSecondSqrt I≠0 := Complex.exp_ne_zero _
  field_simp
  ring_nf
  simp [I_sq]

theorem regular_square_lower {y : ℝ} (hy : 0<y) :
    regularSquareKernel (-I*(y:ℂ))=
      (-(2*(π:ℂ))/(besselSecondSqrt (-I)))*(jOneDensity y:ℂ) := by
  have hz : -I*(y:ℂ)∈Complex.slitPlane := Or.inr (by simpa using (neg_ne_zero.mpr hy.ne'))
  have hr := bessel_perturbation_sqrt_ray false hy
  simp only [besselBoundsDirection,Bool.false_eq_true,if_false] at hr
  have hi : besselI1 (-I*(y:ℂ))= -I*(jOne y:ℂ) := by
    rw [show -I*(y:ℂ)= -(I*(y:ℂ)) by ring,iOne_odd,iOne_jOne];ring
  rw [regular_square_kernel hz,hi,hr]
  unfold jOneDensity
  push_cast
  have hn : (sqrt y:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hy).ne'
  have hs : besselSecondSqrt (-I)≠0 := Complex.exp_ne_zero _
  field_simp
  ring_nf
  simp [I_sq]

end RWZ.QNMFirstCorrection
