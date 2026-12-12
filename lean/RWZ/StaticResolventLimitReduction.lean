import RWZ.StaticResolventLimitTail

namespace RWZ
open Set Filter MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_resolvent_quotient_decay {U : ℝ → ℂ} {H : ℝ → ℝ}
    (hU : Tendsto U atTop (𝓝 0)) (hH : ∀ᶠ x in atTop, 1 ≤ H x) :
    Tendsto (fun x => U x/(H x:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) _ (by simpa using hU.norm)
  filter_upwards [hH] with x hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact div_le_self (norm_nonneg _) hx

/-- Reduction of the ACTUAL right column by integrating its quotient with
the positive left column. W and endpoint decay are primitive ODE data here;
the physical theorem below proves and supplies both. -/
theorem static_resolvent_right_reduction {A : ℝ → ℂ} (H U : ClassicalSolution A)
    (h : ℝ → ℝ) (hh : ∀ x, H.value x = (h x:ℂ)) (hp : ∀ x, 0 < h x)
    (hi : ∀ a, IntegrableOn (fun x => (h x^2)⁻¹) (Ioi a))
    (hq : Tendsto (fun x => U.value x/H.value x) atTop (𝓝 0))
    (hW : denominator H U ≠ 0) (y : ℝ) :
    U.value y/denominator H U = -(h y:ℂ)*(staticInfinityTail h y:ℂ) := by
  have hHnz (x : ℝ) : H.value x ≠ 0 := by rw [hh]; exact Complex.ofReal_ne_zero.mpr (hp x).ne'
  have hd (x : ℝ) : HasDerivAt (fun z => U.value z/H.value z)
      (denominator H U*((h x^2)⁻¹:ℝ)) x := by
    apply ((U.hasDeriv_value x).div (H.hasDeriv_value x) (hHnz x)).congr_deriv
    rw [←wronskianAt_eq_denominator H U x]
    dsimp [wronskianAt,wronskian]
    rw [hh]
    push_cast
    ring
  have hint : IntegrableOn (fun x => denominator H U*(((h x^2)⁻¹:ℝ):ℂ)) (Ioi y) :=
    (Complex.ofRealCLM.integrable_comp (hi y)).const_mul _
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hint hq
  rw [integral_const_mul,zero_sub] at ht
  have hcast := Complex.ofRealCLM.integral_comp_comm (hi y)
  change (∫ x in Ioi y, (((h x^2)⁻¹:ℝ):ℂ)) = (staticInfinityTail h y:ℂ) at hcast
  rw [hcast] at ht
  change denominator H U*(staticInfinityTail h y:ℂ) = -(U.value y/H.value y) at ht
  have hn := congrArg (fun z : ℂ => -z) ht
  simp only [neg_neg,hh] at hn
  calc
    _ = (U.value y/(h y:ℂ))*(h y:ℂ)/denominator H U := by
      field_simp [Complex.ofReal_ne_zero.mpr (hp y).ne']
    _ = _ := by
      rw [←hn]
      field_simp
      <;> ring

theorem static_resolvent_actual_right_reduction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (y : ℝ) :
    let hz : 0 < (s:ℂ).re := by simpa using hs
    let H := GreenKernel.Volt.inClassical hz.le (positive_parameter_nonresonant (s:ℂ) hz).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    let U := GreenKernel.Volt.upClassical hz.le (positive_parameter_nonresonant (s:ℂ) hz).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    U.value y/denominator H U = -(staticResolventHorizon p ell hell s y:ℂ)*
      (staticInfinityTail (staticResolventHorizon p ell hell s) y:ℂ) := by
  dsimp only
  have hz : 0 < (s:ℂ).re := by simpa using hs
  apply static_resolvent_right_reduction _ _ (staticResolventHorizon p ell hell s)
    (static_resolvent_horizon_cast p ell hell hs) (static_resolvent_horizon_positive p ell hell hs)
    (static_resolvent_tail_integrable p ell hell hs)
  · have hu := (GreenKernel.Volt.upClassical_decay hz
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1).1
    have hquot := static_resolvent_quotient_decay hu (show ∀ᶠ x in atTop,
        1 ≤ staticResolventHorizon p ell hell s x by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [static_resolvent_positive_identification p ell hell hs]
      exact (Real.one_le_exp_iff.mpr (mul_nonneg hs.le hx)).trans
        (static_resolvent_in_lower_exp (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1
          (fun z => ((physical_potential_properties p ell hell).2.2 z).le) hs x))
    apply hquot.congr'
    apply Eventually.of_forall
    intro x
    dsimp only
    change _ / _ = _ / complexHorizonIN (physicalPotential p ell) (s:ℂ) x
    rw [static_resolvent_horizon_cast p ell hell hs]
  · exact GreenKernel.Volt.physical_all_UHP_W_nonzero p ell hell hz

theorem static_resolvent_actual_kernel_reduction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    upperPhysicalKernel p ell hell (s:ℂ) (by simpa using hs) x y =
      -(staticResolventHorizon p ell hell s (min x y):ℂ)*
        (staticResolventHorizon p ell hell s (max x y):ℂ)*
        (staticInfinityTail (staticResolventHorizon p ell hell s) (max x y):ℂ) := by
  have hr := static_resolvent_actual_right_reduction p ell hell hs (max x y)
  change _*_/_ = _
  rw [mul_div_assoc,hr]
  change complexHorizonIN _ _ (min x y)*_ = _
  rw [static_resolvent_horizon_cast p ell hell hs]
  ring

end RWZ
