import RWZ.OriginASResiduePole

namespace RWZ
open Real Complex Set Filter Metric Polynomial
open scoped Topology

/-- The actual analytic factor left after clearing the horizon source
pole. No residue coefficient or asymptotic sign is stipulated. -/
noncomputable def originASResidueHorizonNumerator (ell : ℕ) (ρ : ℂ) : ℂ :=
  ((((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ))^2*
    Complex.exp ((removableASIndex ell:ℂ)*ρ)*(originASOutgoingPolynomial ell).eval (ρ-1)^2/ρ

theorem origin_as_residue_horizon_analytic (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) :
    AnalyticAt ℂ (originASResidueHorizonNumerator ell) ρ := by
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((removableASIndex ell:ℂ)*z)) ρ :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hP : AnalyticAt ℂ (fun z : ℂ => (originASOutgoingPolynomial ell).eval (z-1)) ρ :=
    ((originASOutgoingPolynomial ell).differentiable.analyticAt (ρ-1)).comp (f:=fun z : ℂ => z-1)
      (analyticAt_id.sub analyticAt_const)
  exact ((analyticAt_const.mul he).mul (hP.pow 2)).div analyticAt_id h0

theorem origin_as_residue_horizon_density (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) (h1 : ρ≠1) :
    originASResidueDensity ell ρ=
      originASResidueHorizonNumerator ell ρ/(ρ-1)^(removableASIndex ell+1) := by
  have ht := sub_ne_zero.mpr h1
  have hn : (removableASIndex ell:ℂ)=2*(darbouxGamma (multipoleL ell):ℂ) :=
    by exact_mod_cast removable_as_index_frequency ell
  have he : Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*ρ)^2=
      Complex.exp ((removableASIndex ell:ℂ)*ρ) := by
    rw [pow_two,←Complex.exp_add,hn]
    congr 1
    ring
  have hp : (ρ-1)^(removableASIndex ell+1)=((ρ-1)^originASOutgoingExponent ell)^2*(ρ-1) := by
    rw [←pow_mul,←pow_succ]
    congr 1
    rw [origin_as_outgoing_double_exponent]
    omega
  unfold originASResidueDensity originASOutgoingRadial originASOutgoingNumerator originASResidueHorizonNumerator
  rw [hp]
  simp only [div_pow,mul_pow,he]
  field_simp [h0,ht]
  ring

theorem origin_as_residue_horizon_polynomial_zero (ell : ℕ) (hell : 2≤ell) :
    (originASOutgoingPolynomial ell).eval 0=
      ((asHorizonFactor (multipoleL ell-2) (removableASIndex ell)*asOutgoingC (multipoleL ell-2):ℝ):ℂ) := by
  have hN : removableASIndex ell≠0 := (removable_as_index_positive ell hell).ne'
  have he : (originASOutgoingPolynomial ell).eval 0=
      Complex.ofReal ((asOutgoingK (multipoleL ell-2) (removableASIndex ell)).eval 0) := by
    rw [originASOutgoingPolynomial,eval_map]
    simpa only [map_zero] using
      (eval₂_at_apply Complex.ofRealHom (0:ℝ) (p:=asOutgoingK (multipoleL ell-2) (removableASIndex ell)))
  rw [he]
  congr 1
  simp only [asOutgoingK,eval_add,eval_mul,eval_C,eval_pow,eval_X,zero_add,
    zero_pow hN,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero,as_exp_trunc_zero,mul_one]

theorem origin_as_residue_horizon_numerator_nonzero (ell : ℕ) (hell : 2≤ell) :
    originASResidueHorizonNumerator ell 1≠0 := by
  have hb : 0<multipoleL ell-2 := by have := multipole_L_bound ell hell; linarith
  have hd := as_horizon_factor_negative hb _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell)
  have hc : 0<asOutgoingC (multipoleL ell-2) := by unfold asOutgoingC; positivity
  have hp : asHorizonFactor (multipoleL ell-2) (removableASIndex ell)*asOutgoingC (multipoleL ell-2)≠0 :=
    mul_ne_zero hd.ne hc.ne'
  have hs : (((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ)≠0 := by
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (by exact_mod_cast (removable_as_index_positive ell hell).ne') (pow_ne_zero 2 hb.ne'))
  simp only [originASResidueHorizonNumerator,mul_one,sub_self,div_one]
  rw [origin_as_residue_horizon_polynomial_zero ell hell]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) (Complex.exp_ne_zero _))
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp))

end RWZ
