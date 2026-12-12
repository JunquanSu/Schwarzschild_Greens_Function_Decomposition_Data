import RWZ.QNMActualHorizonSource

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

/-- Generic finite real-IVP error with its weighted state estimate DERIVED
from energy. There is no caller bound on the solution or target error. -/
theorem weighted_forward_free_error {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {s : ℂ} (hs : s≠0) (hsR : 1≤‖s‖) (hre : s.re≤0) {u v : ℝ → ℂ}
    (hu : ∀ t,HasDerivAt u (v t) t)
    (hv : ∀ t,HasDerivAt v ((s^2+(V t:ℂ))*u t) t) (A X : ℝ) (hAX : A≤X) :
    ‖Complex.exp (s*(X:ℂ)) • (u X,v X/s)-
      Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ)
        (horizonPeriodLeadingInverse s (A:ℂ) (u A,v A/s)))‖≤
      (sqrt 2*Real.exp (potentialMass V/2)*‖Complex.exp (s*(A:ℂ)) • (u A,v A/s)‖)*
        potentialMass V/‖s‖ := by
  let q := u
  let p := fun t=>v t/s
  let w := fun t=>(V t:ℂ)/s
  let c := horizonPeriodLeadingInverse s (A:ℂ) (u A,v A/s)
  let Z := Complex.exp (2*s*(X:ℂ))
  let Ip := ∫ t in A..X,Complex.exp (-s*(t:ℂ))*w t*q t
  let Im := ∫ t in A..X,Complex.exp (s*(t:ℂ))*w t*q t
  let M := sqrt 2*Real.exp (potentialMass V/2)*‖Complex.exp (s*(A:ℂ)) • (u A,v A/s)‖
  have hM : 0≤M := by dsimp [M]; positivity
  have hq (t : ℝ) : HasDerivAt q (s*p t) t := (horizon_lower_normalized_state_system hs hu hv t).1
  have hp (t : ℝ) : HasDerivAt p (s*q t+w t*q t) t := (horizon_lower_normalized_state_system hs hu hv t).2
  have hw : Continuous w := (Complex.continuous_ofReal.comp hVc).div_const s
  have hint := QNMActualRadial.reciprocal_integrals hw hq hp A X
  have hweighted (t : ℝ) (ht : t∈Icc A X) : ‖Complex.exp (s*(t:ℂ))*q t‖≤M := by
    have he := QNMActualRadial.weighted_real_state hVc hVi hs hsR hre hu hv A t ht.1
    exact (norm_fst_le (Complex.exp (s*(t:ℂ)) • (u t,v t/s))).trans he
  have hsource := QNMActualRadial.stable_source_integrals hVc hVi hre hAX hM q hweighted
  have hIm : ‖Im‖≤M*potentialMass V/‖s‖ := hsource.1
  have hIp : ‖Z*Ip‖≤M*potentialMass V/‖s‖ := hsource.2
  have hinitplus : plusMode s q p A=2*c.1 := by
    dsimp [plusMode,c,p,q]
    rw [horizon_period_leading_inverse_apply]
    ring
  have hinitminus : minusMode s q p A=2*c.2 := by
    dsimp [minusMode,c,p,q]
    rw [horizon_period_leading_inverse_apply]
    ring
  have hplus : plusMode s q p X=2*c.1+Ip := by simpa only [hinitplus] using hint.1
  have hminus : minusMode s q p X=2*c.2-Im := by simpa only [hinitminus] using hint.2
  have he : Z*Complex.exp (-s*(X:ℂ))=Complex.exp (s*(X:ℂ)) := by
    dsimp [Z]
    rw [←Complex.exp_add]
    congr 1
    ring
  have hplus' : Complex.exp (s*(X:ℂ))*(q X+p X)=Z*(2*c.1+Ip) := by
    calc
      _ = Z*plusMode s q p X := by unfold plusMode; rw [←mul_assoc,he]
      _ = _ := by rw [hplus]
  have hminus' : Complex.exp (s*(X:ℂ))*(q X-p X)=2*c.2-Im := hminus
  have hrow1 : Complex.exp (s*(X:ℂ))*q X-(c.1*Z+c.2)=(Z*Ip-Im)/2 := by
    linear_combination (1/2:ℂ)*hplus'+(1/2:ℂ)*hminus'
  have hrow2 : Complex.exp (s*(X:ℂ))*p X-(c.1*Z-c.2)=(Z*Ip+Im)/2 := by
    linear_combination (1/2:ℂ)*hplus'-(1/2:ℂ)*hminus'
  have hsq : Complex.exp (s*(X:ℂ))*Complex.exp (s*(X:ℂ))=Z := by
    rw [←Complex.exp_add]
    dsimp [Z]
    congr 1
    ring
  have hmodel : Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)=
      (c.1*Z+c.2,c.1*Z-c.2) := by
    rw [horizon_period_leading_frame_apply]
    simp only [Prod.smul_mk,smul_eq_mul,mul_add,mul_sub,←mul_assoc,hsq,
      horizon_period_leading_exp_cancel,one_mul]
    apply Prod.ext <;> dsimp only <;> ring
  change ‖Complex.exp (s*(X:ℂ)) • (q X,p X)-
      Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)‖≤M*potentialMass V/‖s‖
  rw [hmodel]
  have herror : Complex.exp (s*(X:ℂ)) • (q X,p X)-(c.1*Z+c.2,c.1*Z-c.2)=
      ((Z*Ip-Im)/2,(Z*Ip+Im)/2) := Prod.ext hrow1 hrow2
  rw [herror,Prod.norm_def,norm_div,norm_div,Complex.norm_ofNat]
  apply max_le
  · exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hIp hIm))
      (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)
  · exact ((div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hIp hIm))
      (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

end RWZ.QNMActualHorizon
