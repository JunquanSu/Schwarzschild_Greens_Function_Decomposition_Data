import RWZ.QNMFirstCorrectionPotential
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def halfWeight (t : ℝ) : ℝ := 1/sqrt (1+|t|)

theorem half_weight_continuous : Continuous halfWeight := by
  unfold halfWeight
  exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add _root_.continuous_abs))
    (fun t=>(sqrt_pos.mpr (by positivity : (0:ℝ)<1+|t|)).ne')

theorem half_weight_nonneg (t : ℝ) : 0≤halfWeight t := by unfold halfWeight;positivity

theorem half_weight_positive_integral {T : ℝ} (hT : 0≤T) :
    (∫t in (0:ℝ)..T,halfWeight t)=2*sqrt (1+T)-2 := by
  have hder (t : ℝ) (ht : t∈uIcc (0:ℝ) T) :
      HasDerivAt (fun u : ℝ=>2*sqrt (1+u)) (halfWeight t) t := by
    rw [uIcc_of_le hT] at ht
    have hp : 0<1+t := by linarith only [ht.1]
    have hh := ((Real.hasDerivAt_sqrt hp.ne').comp t ((hasDerivAt_id t).const_add 1)).const_mul 2
    convert hh using 1
    simp only [halfWeight,abs_of_nonneg ht.1]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (half_weight_continuous.intervalIntegrable 0 T)
  simpa only [add_zero,sqrt_one,mul_one] using hi

theorem half_weight_integral {T : ℝ} (hT : 0≤T) :
    (∫t in -T..T,halfWeight t)=4*(sqrt (1+T)-1) := by
  have he : (∫t in -T..(0:ℝ),halfWeight t)=(∫t in (0:ℝ)..T,halfWeight t) := by
    have hh := intervalIntegral.integral_comp_neg (f:=halfWeight) (a:=(0:ℝ)) (b:=T)
    simpa only [neg_zero,halfWeight,abs_neg] using hh.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (half_weight_continuous.intervalIntegrable (-T) 0)
    (half_weight_continuous.intervalIntegrable 0 T),he,half_weight_positive_integral hT]
  ring

theorem right_point_inverse_half_weight (t : ℝ) :
    1/sqrt ‖rightPoint t‖≤2*halfWeight t := by
  have hn1 := right_point_norm_lower t
  have hnt : |t|≤‖rightPoint t‖ := by
    simpa [rightPoint] using Complex.abs_im_le_norm (rightPoint t)
  have hp : 0<‖rightPoint t‖ := zero_lt_one.trans_le hn1
  have hx : 0<1+|t| := by positivity
  have hs : sqrt (1+|t|)/2≤sqrt ‖rightPoint t‖ := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    rw [div_pow,sq_sqrt hx.le]
    norm_num
    linarith only [hn1,hnt]
  unfold halfWeight
  rw [mul_one_div]
  apply (div_le_div_iff₀ (sqrt_pos.mpr hp) (sqrt_pos.mpr hx)).mpr
  linarith only [hs]

end RWZ.QNMFirstCorrection
