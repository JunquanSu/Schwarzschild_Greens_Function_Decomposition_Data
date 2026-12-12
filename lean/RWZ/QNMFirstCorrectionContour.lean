import RWZ.QNMFirstCorrectionTail
import RWZ.QNMFirstCorrectionRectangle

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem regular_axis_continuous : Continuous (fun y : ℝ=>regularSquareKernel ((y:ℂ)*I)) :=
  regular_square_continuous_closed_right.comp_continuous (by fun_prop) (by intro y;simp)

theorem finite_regular_ray (upper : Bool) {T : ℝ} (hT : 0≤T) :
    (∫y : ℝ in (0:ℝ)..T,regularSquareKernel ((if upper then I else -I)*(y:ℂ)))=
      (-(2*(π:ℂ))/besselSecondSqrt (if upper then I else -I))*(truncatedJ T:ℂ) := by
  calc
    _=∫y : ℝ in (0:ℝ)..T,(-(2*(π:ℂ))/besselSecondSqrt (if upper then I else -I))*(jOneDensity y:ℂ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with y
      intro hy
      have hy' : y∈Ioc (0:ℝ) T := by simpa only [uIoc_of_le hT] using hy
      cases upper
      · exact regular_square_lower hy'.1
      · exact regular_square_upper hy'.1
    _=_ := by rw [intervalIntegral.integral_const_mul];congr 1;exact intervalIntegral.integral_ofReal

noncomputable def axisDown (T : ℝ) : ℂ :=
  -I*(∫y in (-T)..T,regularSquareKernel ((y:ℂ)*I))
noncomputable def shiftedDown (T : ℝ) : ℂ :=
  -I*(∫y in (-T)..T,regularSquareKernel (1+(y:ℂ)*I))

theorem axis_down_identity {T : ℝ} (hT : 0≤T) :
    axisDown T=2*(π:ℂ)*I*(sqrt 2:ℂ)*(truncatedJ T:ℂ) := by
  have hc := regular_axis_continuous
  have hleft : IntervalIntegrable (fun y : ℝ=>regularSquareKernel ((y:ℂ)*I)) volume (-T) 0 :=
    hc.intervalIntegrable (-T) 0
  have hright : IntervalIntegrable (fun y : ℝ=>regularSquareKernel ((y:ℂ)*I)) volume 0 T :=
    hc.intervalIntegrable 0 T
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    hleft hright
  have hneg : (∫y in (-T)..(0:ℝ),regularSquareKernel ((y:ℂ)*I))=
      ∫y : ℝ in (0:ℝ)..T,regularSquareKernel (-I*(y:ℂ)) := by
    symm
    simpa only [neg_zero,Complex.ofReal_neg,mul_comm,neg_mul,mul_neg] using
      (intervalIntegral.integral_comp_neg (f:=fun y : ℝ=>regularSquareKernel ((y:ℂ)*I)) (a:=0) (b:=T))
  have hpos : (∫y : ℝ in (0:ℝ)..T,regularSquareKernel ((y:ℂ)*I))=
      ∫y : ℝ in (0:ℝ)..T,regularSquareKernel (I*(y:ℂ)) := by congr 1;funext y;rw [mul_comm]
  unfold axisDown
  have hlo := finite_regular_ray false hT
  have hhi := finite_regular_ray true hT
  simp only [Bool.false_eq_true,if_false,if_true] at hlo hhi
  rw [←hadd,hneg,hpos,hlo,hhi]
  calc
    _=2*(π:ℂ)*I*((besselSecondSqrt I)⁻¹+(besselSecondSqrt (-I))⁻¹)*(truncatedJ T:ℂ) := by ring
    _=_ := by rw [sqrt_ray_inverse_sum]

theorem axis_down_tail_bound : ∃C : ℝ,0<C ∧ ∀T : ℝ,1≤T →
    ‖axisDown T-regularDownwardRayIntegral‖≤C/sqrt T := by
  obtain ⟨M,hM,hm⟩ := jOne_tail_integral_bound
  let c : ℂ := 2*(π:ℂ)*I*(sqrt 2:ℂ)
  refine ⟨2*M*‖c‖+1,by positivity,?_⟩
  intro T hT
  have hTp : 0<T := zero_lt_one.trans_le hT
  have ht := jOne_truncation_identity hTp.le
  have hnon : 0≤jOneIntegral-truncatedJ T := by
    rw [ht]
    exact setIntegral_nonneg measurableSet_Ioi (fun y _=>jOne_density_nonneg y)
  have hd : |truncatedJ T-jOneIntegral|≤2*M/sqrt T := by
    rw [abs_sub_comm,abs_of_nonneg hnon,ht]
    exact hm T hT
  have he : axisDown T-regularDownwardRayIntegral=c*((truncatedJ T-jOneIntegral:ℝ):ℂ) := by
    rw [axis_down_identity hTp.le,regular_downward_ray_integral]
    dsimp [c]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg c)).trans (by
    have hh : ‖c‖*(2*M/sqrt T)=(2*M*‖c‖)/sqrt T := by ring
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg T))

/-- The ACTUAL shifted Bessel contour has the correct oriented nonzero
matrix coefficient with its quantitative tail. No contour identity premise. -/
theorem actual_regular_contour_error : ∃C : ℝ,0<C ∧ ∀T : ℝ,1≤T →
    ‖shiftedDown T-regularDownwardRayIntegral‖≤C/sqrt T := by
  obtain ⟨C,hC,haxis⟩ := axis_down_tail_bound
  let K := 2*(2*unitBound*Real.exp 1)^2
  refine ⟨K+C,by dsimp [K];positivity,?_⟩
  intro T hT
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hshift : ‖shiftedDown T-axisDown T‖≤K/(T*sqrt T) := by
    have he : shiftedDown T-axisDown T= -(I*(∫y in (-T)..T,regularSquareKernel (1+(y:ℂ)*I))-
      I*(∫y in (-T)..T,regularSquareKernel ((y:ℂ)*I))) := by unfold shiftedDown axisDown;ring
    rw [he,norm_neg]
    exact regular_vertical_shift_bound hT
  calc
    _≤‖shiftedDown T-axisDown T‖+‖axisDown T-regularDownwardRayIntegral‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤K/(T*sqrt T)+C/sqrt T := add_le_add hshift (haxis T hT)
    _≤K/sqrt T+C/sqrt T := by
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by dsimp [K];positivity) (sqrt_pos.mpr hTp)
        (by nlinarith only [hT,sqrt_nonneg T])
    _=(K+C)/sqrt T := by ring

end RWZ.QNMFirstCorrection
