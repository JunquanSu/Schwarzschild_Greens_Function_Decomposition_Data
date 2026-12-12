import RWZ.PIAExteriorDensity

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def piaExteriorWindow (p : Parity) (ell : ℕ) (X Y d : ℝ) (N : ℕ) : ℂ :=
  (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
    ∫ ν in (N:ℝ)..((N:ℝ)+1), piaCutDensity p ell ν X Y (X+Y+d)

theorem pia_exterior_window_as_unit_integral (p : Parity) (ell : ℕ)
    (X Y d : ℝ) (N : ℕ) :
    piaExteriorWindow p ell X Y d N=
      ∫ x : ℝ in (0:ℝ)..1, (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
        piaCutDensity p ell ((N:ℝ)+x) X Y (X+Y+d) := by
  unfold piaExteriorWindow
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left
      (fun ν => piaCutDensity p ell ν X Y (X+Y+d)) (N:ℝ)]
  simp only [add_zero]

theorem pia_exterior_model_prefactor_norm (p : Parity) :
    ‖2*Complex.I*(piaEndpointParityPhase p:ℂ)‖=2 := by
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,pia_endpoint_parity_phase_abs]
  norm_num

/-- Actual normalized unit-window integral, with explicit strength premise.
The nonzero limiting moment, once composed below, tests the integral itself. -/
theorem pia_exterior_window_error_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y d Cq ν0 : ℝ} {N : ℕ} (hX : 0<X) (hY : 0<Y) (hd : 0<d) (hCq : 0≤Cq)
    (hN : max 1 ν0≤(N:ℝ))
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    ‖piaExteriorWindow p ell X Y d N-
      (2*Complex.I*(piaEndpointParityPhase p:ℂ))*(piaExteriorMoment d:ℂ)‖≤
      piaExteriorRemainderConstant p ell Cq*Real.exp d/Real.sqrt (N:ℝ)+
        2*Real.exp d/(N:ℝ) := by
  have hN1 : 1≤(N:ℝ) := (le_max_left _ _).trans hN
  have hNp : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  let c : ℂ := 2*Complex.I*(piaEndpointParityPhase p:ℂ)
  let f := fun x : ℝ => (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
    piaCutDensity p ell ((N:ℝ)+x) X Y (X+Y+d)
  let m := fun x : ℝ => Real.exp (d*x)*Real.cos (2*Real.pi*x)*((N:ℝ)/((N:ℝ)+x))
  have hmaps : MapsTo (fun x : ℝ => (N:ℝ)+x) (uIcc (0:ℝ) 1) (Ioi 0) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact add_pos_of_pos_of_nonneg hNp hx.1
  have hfc : ContinuousOn f (uIcc (0:ℝ) 1) :=
    continuousOn_const.mul ((pia_density_continuous p ell hell hX hY (X+Y+d)).comp
      (by fun_prop) hmaps)
  have hmc : ContinuousOn m (uIcc (0:ℝ) 1) := by
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact (hmaps hx).ne'
  have hiF : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable
  have hiM : IntervalIntegrable (fun x : ℝ => c*(m x:ℂ)) volume 0 1 :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hmc)).intervalIntegrable
  have hsmall : ‖(∫ x in (0:ℝ)..1, f x)-c*((∫ x in (0:ℝ)..1,m x):ℝ)‖≤
      piaExteriorRemainderConstant p ell Cq*Real.exp d/Real.sqrt (N:ℝ) := by
    rw [←intervalIntegral.integral_ofReal,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub hiF hiM]
    have hb (x : ℝ) (hx : x∈uIoc (0:ℝ) 1) :
        ‖f x-c*(m x:ℂ)‖≤piaExteriorRemainderConstant p ell Cq*Real.exp d/Real.sqrt (N:ℝ) := by
      have hxx : x∈Icc (0:ℝ) 1 := by
        rw [uIoc_of_le (by norm_num)] at hx
        exact ⟨hx.1.le,hx.2⟩
      have hν0 : ν0≤(N:ℝ)+x := (le_max_right 1 ν0).trans (hN.trans (by linarith only [hxx.1]))
      exact pia_exterior_scaled_window_error_given_strength p ell hell hX hY hd hCq hN1 hxx (hq _ hν0)
    simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hmodel : ‖c*((∫ x in (0:ℝ)..1,m x):ℝ)-c*(piaExteriorMoment d:ℂ)‖≤
      2*Real.exp d/(N:ℝ) := by
    rw [←mul_sub,norm_mul,show ‖c‖=2 from pia_exterior_model_prefactor_norm p,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (pia_exterior_model_window_error hd hNp) (by norm_num)).trans_eq (by ring)
  rw [pia_exterior_window_as_unit_integral]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsmall hmodel)

end RWZ.RightJost
