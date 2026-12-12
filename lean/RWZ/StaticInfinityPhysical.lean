import RWZ.StaticInfinityState

namespace RWZ
open Set Filter Polynomial Finset
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def staticInfinityExpansion (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) : PhysicalHorizonExpansion :=
  match p with
  | .axial => physicalRWExpansion (multipoleL ell)
  | .polar => physicalZerilliExpansion ((multipoleL ell-2)/2) (static_polar_lambda_bound ell hell)

noncomputable def staticInfinityHorizon (p : Parity) (ell : ℕ) (x : ℝ) : ℝ :=
  match p with
  | .axial => (staticRWHorizonPolynomial ell).eval (exteriorRho x)
  | .polar => staticPolarRadius ell (exteriorRho x)

theorem static_infinity_actual_horizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    canonicalHorizon (staticInfinityExpansion p ell hell) 0 x = (staticInfinityHorizon p ell x:ℂ) := by
  cases p
  · exact static_rw_canonical_ell ell hell x
  · exact static_polar_canonical_radius ell hell x

theorem static_infinity_aux_ge_one (d : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    1 ≤ (staticHorizonAux d).eval u := by
  have h := single_le_sum (fun m (_ : m ∈ range (d+1)) =>
    mul_nonneg (static_horizon_coeff_nonneg d m) (pow_nonneg hu m))
    (show 0 ∈ range (d+1) by simp)
  have he : (staticHorizonAux d).eval u = ∑ m ∈ range (d+1), staticHorizonCoeff d m*u^m := by
    simp [staticHorizonAux,eval_finset_sum]
  rw [he]
  simpa only [static_horizon_coeff_zero,pow_zero,mul_one] using h

theorem static_infinity_rw_ge_cube (ell : ℕ) (r : ℝ) (hr : 1 < r) :
    r^3 ≤ (staticRWHorizonPolynomial ell).eval r := by
  simp only [staticRWHorizonPolynomial,staticRWPolynomial,eval_mul,eval_pow,eval_X,
    eval_comp,eval_sub,eval_one]
  exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) (static_infinity_aux_ge_one _ _ (by linarith))

theorem static_infinity_polar_ge_rw (ell : ℕ) (hell : 2 ≤ ell) (r : ℝ) (hr : 1 < r) :
    (staticRWHorizonPolynomial ell).eval r ≤ staticPolarRadius ell r := by
  have hL := multipole_L_bound ell hell
  have hg := static_polar_gamma_positive hL
  have hP := static_rw_polynomial_positive (ell-2) r hr
  have hD := static_polar_rw_radial_derivative_positive (ell-2) r hr
  have hu : darbouxGamma (multipoleL ell) ≤ staticPolarURadius (multipoleL ell) r := by
    unfold staticPolarURadius
    have hr0 : 0 < r := by linarith
    have hr1 : 0 < r-1 := by linarith
    have hL2 : 0 ≤ multipoleL ell-2 := by linarith
    have : 0 ≤ 3*(r-1)/(r^2*((multipoleL ell-2)*r+3)) :=
      div_nonneg (by positivity) (by positivity)
    linarith
  unfold staticPolarRadius
  apply (le_div_iff₀ hg).mpr
  have hv : 0 ≤ (r-1)/r := div_nonneg (by linarith) (by linarith)
  change 0 < (staticRWHorizonPolynomial ell).eval r at hP
  change 0 < (staticRWHorizonPolynomial ell).derivative.eval r at hD
  nlinarith [mul_nonneg hD.le hv, mul_nonneg (sub_nonneg.mpr hu) hP.le]

theorem static_infinity_horizon_ge_cube (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    exteriorRho x^3 ≤ staticInfinityHorizon p ell x := by
  cases p
  · exact static_infinity_rw_ge_cube ell _ (exterior_rho_gt_one x)
  · exact (static_infinity_rw_ge_cube ell _ (exterior_rho_gt_one x)).trans
      (static_infinity_polar_ge_rw ell hell _ (exterior_rho_gt_one x))

theorem static_infinity_real_state {f : ℝ → ℂ} {P V : ℝ → ℝ}
    (hf : ∀ x, f x = (P x:ℂ)) (hd : ∀ x, HasDerivAt f (deriv f x) x)
    (hdd : ∀ x, HasDerivAt (deriv f) ((V x:ℂ)*f x) x) :
    (∀ x, DifferentiableAt ℝ P x) ∧ (∀ x, HasDerivAt (deriv P) (V x*P x) x) := by
  have he : (fun x => (f x).re) = P := funext (fun x => by rw [hf]; rfl)
  have hreal (x : ℝ) : HasDerivAt P (deriv f x).re x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x)
    change HasDerivAt (fun y => (f y).re) (deriv f x).re x at h
    rwa [he] at h
  have hde : deriv P = fun x => (deriv f x).re := funext (fun x => (hreal x).deriv)
  refine ⟨fun x => (hreal x).differentiableAt, ?_⟩
  intro x
  rw [hde]
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hdd x)
  simpa only [Complex.reCLM_apply,hf,←Complex.ofReal_mul,Complex.ofReal_re] using h

theorem static_infinity_horizon_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (∀ x, DifferentiableAt ℝ (staticInfinityHorizon p ell) x) ∧
      (∀ x, HasDerivAt (deriv (staticInfinityHorizon p ell))
        (physicalPotential p ell x*staticInfinityHorizon p ell x) x) := by
  apply static_infinity_real_state (static_infinity_actual_horizon p ell hell)
  · intro x
    exact (continued_horizon_derivative (staticInfinityExpansion p ell hell).continuous
      (staticInfinityExpansion p ell hell).w (horizonExpansionAnchor _) 0 x).differentiableAt.hasDerivAt
  · intro x
    have hv : (staticInfinityExpansion p ell hell).V = physicalPotential p ell := by cases p <;> rfl
    simpa only [hv,zero_pow (by decide : 2 ≠ 0),zero_add] using
      canonical_horizon_ode (staticInfinityExpansion p ell hell) 0 x

theorem static_infinity_horizon_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Continuous (staticInfinityHorizon p ell) :=
  continuous_iff_continuousAt.mpr (fun x => ((static_infinity_horizon_state p ell hell).1 x).continuousAt)

end RWZ
