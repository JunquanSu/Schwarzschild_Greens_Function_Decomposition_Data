import RWZ.NonASStripIncidenceWhole
import RWZ.NonASStripIncidenceLocal

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog
open scoped Topology

noncomputable def realPhi (r : ℝ) : ℝ := r+Real.log (1-r)
noncomputable def boundaryPoint (r : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  (realPhi r:ℂ)+(NegativeRadialCharts.sign upper:ℂ)*((Real.pi-t:ℝ):ℂ)*Complex.I
noncomputable def boundaryArgument (r : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  -Complex.exp (boundaryPoint r upper t)
noncomputable def boundaryRho (r : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  physicalComplexRho (boundaryArgument r upper t)

theorem real_phi_negative {r : ℝ} (hr : 0<r) (h1 : r<1) : realPhi r<0 := by
  have hl := Real.log_lt_sub_one_of_pos (by linarith : 0<1-r) (by linarith : 1-r≠1)
  unfold realPhi
  linarith

theorem boundary_point_re (r t : ℝ) (upper : Bool) : (boundaryPoint r upper t).re=realPhi r := by
  simp [boundaryPoint]

theorem boundary_point_continuous (r : ℝ) (upper : Bool) : Continuous (boundaryPoint r upper) := by
  unfold boundaryPoint
  fun_prop

theorem boundary_point_half_strip {r t : ℝ}
    (upper : Bool) (ht : 0<t) (htpi : t<Real.pi) : boundaryPoint r upper t∈halfStrip upper := by
  constructor
  · cases upper <;> simp only [boundaryPoint,NegativeRadialCharts.sign,Bool.false_eq_true,if_false,if_true,
      horizonExteriorStateStrip,mem_setOf_eq,mem_Ioo,add_im,ofReal_im,mul_im,mul_re,ofReal_re,
      I_im,I_re,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    all_goals (constructor <;> linarith [Real.pi_pos])
  · cases upper <;> simp [boundaryPoint,NegativeRadialCharts.domain,NegativeRadialCharts.sign] <;> linarith

theorem boundary_argument_norm (r t : ℝ) (upper : Bool) :
    ‖boundaryArgument r upper t‖=Real.exp (realPhi r) := by
  rw [boundaryArgument,norm_neg,Complex.norm_exp,boundary_point_re]

theorem boundary_argument_zero {r : ℝ} (h1 : r<1) (upper : Bool) :
    boundaryArgument r upper 0=HorizonObstructionLeaver.horizonCoordinate ((r:ℂ)-1) := by
  have he : Complex.exp ((NegativeRadialCharts.sign upper:ℂ)*(Real.pi:ℂ)*Complex.I)= -1 := by
    cases upper
    · simp only [NegativeRadialCharts.sign,Bool.false_eq_true,if_false,ofReal_neg,ofReal_one,neg_one_mul]
      rw [show -(Real.pi:ℂ)*Complex.I= -((Real.pi:ℂ)*Complex.I) by ring,Complex.exp_neg,Complex.exp_pi_mul_I]
      norm_num
    · simp [NegativeRadialCharts.sign,Complex.exp_pi_mul_I]
  have hφ : Real.exp (realPhi r)=Real.exp r*(1-r) := by
    rw [realPhi,Real.exp_add,Real.exp_log (by linarith : 0<1-r)]
  simp only [boundaryArgument,boundaryPoint,sub_zero,Complex.exp_add,he,mul_neg_one,neg_neg]
  rw [←Complex.ofReal_exp,hφ]
  unfold HorizonObstructionLeaver.horizonCoordinate
  rw [show 1+((r:ℂ)-1)=(r:ℂ) by ring,←Complex.ofReal_exp]
  push_cast
  ring

theorem actual_boundary_rho_zero {r : ℝ} (hr : 0<r) (h1 : r<1) (upper : Bool) :
    boundaryRho r upper 0=(r:ℂ) := by
  have hu : ‖(r:ℂ)-1‖≤1 := by
    rw [show (r:ℂ)-1=((r-1:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith : r-1<0)]
    linarith
  have hz : ‖HorizonObstructionLeaver.horizonCoordinate ((r:ℂ)-1)‖<1 := by
    rw [←boundary_argument_zero h1 upper,boundary_argument_norm]
    exact Real.exp_lt_one_iff.mpr (real_phi_negative hr h1)
  rw [boundaryRho,boundary_argument_zero h1 upper,HorizonObstructionLeaver.actual_Lambert_coordinate hu hz]
  ring

theorem actual_boundary_rho_tendsto {r : ℝ} (hr : 0<r) (h1 : r<1) (upper : Bool) :
    Tendsto (boundaryRho r upper) (𝓝[>] (0:ℝ)) (𝓝 (r:ℂ)) := by
  have ha : Continuous (boundaryArgument r upper) := (Complex.continuous_exp.comp (boundary_point_continuous r upper)).neg
  have hz : boundaryArgument r upper 0∈ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [boundary_argument_norm]
    exact Real.exp_lt_one_iff.mpr (real_phi_negative hr h1)
  have hc := (physical_complex_rho_analytic _ hz).continuousAt.comp ha.continuousAt
  have he : ContinuousAt (boundaryRho r upper) 0 := hc
  simpa only [actual_boundary_rho_zero hr h1 upper] using he.tendsto.mono_left nhdsWithin_le_nhds

/-- The actual inverse at strict boundary-approach points stays in the
chosen radial half-plane, rather than being reset to a principal branch. -/
theorem actual_boundary_rho_domain {r t : ℝ} (hr : 0<r) (h1 : r<1)
    (upper : Bool) (ht : 0<t) (htpi : t<Real.pi) :
    boundaryRho r upper t∈NegativeRadialCharts.domain upper := by
  have hh := actual_strip_rho_domain (boundary_point_half_strip (r:=r) upper ht htpi)
  rw [horizon_exterior_state_rho_left (by rw [boundary_point_re];exact real_phi_negative hr h1)] at hh
  exact hh

end RWZ.NonASStripIncidence
