import RWZ.QNMActualRadialEnergy

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- Stable real-interval kernel estimate. This generic integral lemma is
instantiated below with the PROVED actual weighted state bound. -/
theorem weighted_kernel_integral {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    (s : ℂ) {A X M : ℝ} (hAX : A≤X) (hM : 0≤M) (K f : ℝ → ℂ)
    (hK : ∀ t∈Icc A X,‖K t‖≤1) (hf : ∀ t∈Icc A X,‖f t‖≤M) :
    ‖∫ t in A..X,K t*((V t:ℂ)/s)*f t‖≤M*potentialMass V/‖s‖ := by
  let g := fun t => (M/‖s‖)*|V t|
  have hgi : IntervalIntegrable g volume A X :=
    (continuous_const.mul hVc.abs).intervalIntegrable A X
  have hbound : ∀ᵐ t ∂volume.restrict (uIoc A X),‖K t*((V t:ℂ)/s)*f t‖≤g t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' : t∈Icc A X := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hAX] using ht)
    dsimp [g]
    rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 1*(|V t|/‖s‖)*M := by gcongr <;> first | exact hK t ht' | exact hf t ht'
      _ = _ := by ring
  have he := intervalIntegral.norm_integral_le_of_norm_le hbound hgi
  have hnonneg : 0≤∫ t in A..X,g t := intervalIntegral.integral_nonneg hAX (by
    intro t _; dsimp [g]; positivity)
  rw [abs_of_nonneg hnonneg] at he
  apply he.trans
  rw [show (∫ t in A..X,g t)=(M/‖s‖)*(∫ t in A..X,|V t|) from
    intervalIntegral.integral_const_mul _ _]
  exact (mul_le_mul_of_nonneg_left (horizon_lower_interval_mass_bound hVi hAX) (by positivity)).trans_eq (by ring)

/-- Exact reciprocal integrals on a general real interval; the plus mode
will be multiplied by exp(2sX) BEFORE its integral is estimated. -/
theorem reciprocal_integrals {s : ℂ} {w q p : ℝ → ℂ} (hw : Continuous w)
    (hq : ∀ x,HasDerivAt q (s*p x) x)
    (hp : ∀ x,HasDerivAt p (s*q x+w x*q x) x) (A X : ℝ) :
    ExteriorMatchingEndpoint.plusMode s q p X=ExteriorMatchingEndpoint.plusMode s q p A+
      (∫ t in A..X,Complex.exp (-s*(t:ℂ))*w t*q t) ∧
    ExteriorMatchingEndpoint.minusMode s q p X=ExteriorMatchingEndpoint.minusMode s q p A-
      (∫ t in A..X,Complex.exp (s*(t:ℂ))*w t*q t) := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hq x).continuousAt)
  have hcplus : Continuous (fun t : ℝ => Complex.exp (-s*(t:ℂ))*w t*q t) := by fun_prop
  have hcminus : Continuous (fun t : ℝ => -Complex.exp (s*(t:ℂ))*w t*q t) := by fun_prop
  have hpint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ExteriorMatchingEndpoint.plus_mode_derivative (hq t) (hp t)) (hcplus.intervalIntegrable A X)
  have hmint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ExteriorMatchingEndpoint.minus_mode_derivative (hq t) (hp t)) (hcminus.intervalIntegrable A X)
  have hmneg : (∫ t in A..X,-Complex.exp (s*(t:ℂ))*w t*q t)=
      -(∫ t in A..X,Complex.exp (s*(t:ℂ))*w t*q t) := by
    simp only [neg_mul,intervalIntegral.integral_neg]
  rw [hmneg] at hmint
  constructor
  · linear_combination -hpint
  · linear_combination -hmint

/-- Two stable source integrals; neither exp(2sX) nor an incoming integral
is bounded separately by a large growing exponential. -/
theorem stable_source_integrals {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {s : ℂ} (hre : s.re≤0) {A X M : ℝ} (hAX : A≤X) (hM : 0≤M) (q : ℝ → ℂ)
    (hq : ∀ t∈Icc A X,‖Complex.exp (s*(t:ℂ))*q t‖≤M) :
    ‖∫ t in A..X,Complex.exp (s*(t:ℂ))*((V t:ℂ)/s)*q t‖≤M*potentialMass V/‖s‖ ∧
    ‖Complex.exp (2*s*(X:ℂ))*(∫ t in A..X,Complex.exp (-s*(t:ℂ))*((V t:ℂ)/s)*q t)‖≤
      M*potentialMass V/‖s‖ := by
  constructor
  · have he := weighted_kernel_integral hVc hVi s hAX hM (fun _=>1)
      (fun t=>Complex.exp (s*(t:ℂ))*q t) (by intro t _; simp) hq
    convert he using 1
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    ring
  · have hK (t : ℝ) (ht : t∈Icc A X) : ‖Complex.exp (2*s*((X-t:ℝ):ℂ))‖≤1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      have hh : 0≤X-t := sub_nonneg.mpr ht.2
      norm_num
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hre hh]
    have he := weighted_kernel_integral hVc hVi s hAX hM
      (fun t=>Complex.exp (2*s*((X-t:ℝ):ℂ))) (fun t=>Complex.exp (s*(t:ℂ))*q t) hK hq
    have hi : Complex.exp (2*s*(X:ℂ))*(∫ t in A..X,Complex.exp (-s*(t:ℂ))*((V t:ℂ)/s)*q t)=
        ∫ t in A..X,Complex.exp (2*s*((X-t:ℝ):ℂ))*((V t:ℂ)/s)*(Complex.exp (s*(t:ℂ))*q t) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      have hp : Complex.exp (2*s*(X:ℂ))*Complex.exp (-s*(t:ℂ))=
          Complex.exp (2*s*((X-t:ℝ):ℂ))*Complex.exp (s*(t:ℂ)) := by
        rw [←Complex.exp_add,←Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        _ = (Complex.exp (2*s*(X:ℂ))*Complex.exp (-s*(t:ℂ)))*((V t:ℂ)/s)*q t := by ring
        _ = _ := by rw [hp]; ring
    rw [hi]
    exact he

end RWZ.QNMActualRadial
