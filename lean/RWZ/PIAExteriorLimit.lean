import RWZ.PIAExteriorWindow
import RWZ.HorizonPhysicalModesBounds

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem pia_exterior_window_limit_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y d Cq ν0 : ℝ} (hX : 0<X) (hY : 0<Y) (hd : 0<d) (hCq : 0≤Cq)
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    Tendsto (piaExteriorWindow p ell X Y d) atTop
      (𝓝 ((2*Complex.I*(piaEndpointParityPhase p:ℂ))*(piaExteriorMoment d:ℂ))) := by
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      piaExteriorRemainderConstant p ell Cq*Real.exp d/Real.sqrt (N:ℝ)+
        2*Real.exp d/(N:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_const_nhds.div_atTop horizon_mode_sqrt_atTop).add
      (tendsto_const_nhds.div_atTop hnat)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _)) ?_ hlim
  filter_upwards [hnat.eventually_ge_atTop (max 1 ν0)] with N hN
  exact pia_exterior_window_error_given_strength p ell hell hX hY hd hCq hN hq

theorem pia_exterior_window_limit_nonzero (p : Parity) {d : ℝ} (hd : 0<d) :
    (2*Complex.I*(piaEndpointParityPhase p:ℂ))*(piaExteriorMoment d:ℂ)≠0 := by
  intro h
  have hn := congrArg norm h
  rw [norm_mul,pia_exterior_model_prefactor_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pia_exterior_moment_positive hd),norm_zero] at hn
  nlinarith only [pia_exterior_moment_positive hd,hn]

end RWZ.RightJost
