import RWZ.PhysicalFrobeniusPropagationIntegral

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 800000

abbrev RadialState := ℂ × ℂ

noncomputable def radialFreeState : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0
noncomputable def radialPotentialState : RadialState →L[ℂ] RadialState :=
  (0 : RadialState →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

noncomputable def radialStateGenerator (V : ℝ → ℝ) (a : ℝ) (s : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  radialFreeState+(s^2+(V (a+t):ℂ)) • radialPotentialState

theorem radial_state_generator_apply (V : ℝ → ℝ) (a : ℝ) (s : ℂ) (t : ℝ) (v : RadialState) :
    radialStateGenerator V a s t v = (v.2,(s^2+(V (a+t):ℂ))*v.1) := by
  simp [radialStateGenerator,radialFreeState,radialPotentialState]

theorem radial_state_generator_continuous {V : ℝ → ℝ} (hV : Continuous V) (a : ℝ) (s : ℂ) :
    Continuous (radialStateGenerator V a s) := by unfold radialStateGenerator; fun_prop

theorem radial_state_generator_analytic (V : ℝ → ℝ) (a t : ℝ) :
    Differentiable ℂ (fun s => radialStateGenerator V a s t) := by unfold radialStateGenerator; fun_prop

theorem radial_state_generator_bound (V : ℝ → ℝ) (a : ℝ) (s : ℂ) (t : ℝ) :
    ‖radialStateGenerator V a s t‖ ≤ 1+‖s‖^2+|V (a+t)| := by
  have hF : ‖radialFreeState‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound radialFreeState (by norm_num)
    intro v
    change max ‖v.2‖ ‖(0:ℂ)‖ ≤ 1*max ‖v.1‖ ‖v.2‖
    rw [norm_zero,one_mul]
    exact max_le (le_max_right _ _) (le_trans (norm_nonneg _) (le_max_left _ _))
  have hP : ‖radialPotentialState‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound radialPotentialState (by norm_num)
    intro v
    change max ‖(0:ℂ)‖ ‖v.1‖ ≤ 1*max ‖v.1‖ ‖v.2‖
    rw [norm_zero,one_mul]
    exact max_le (le_trans (norm_nonneg _) (le_max_left _ _)) (le_max_left _ _)
  calc
    _ ≤ ‖radialFreeState‖+‖(s^2+(V (a+t):ℂ)) • radialPotentialState‖ := norm_add_le _ _
    _ = ‖radialFreeState‖+‖s^2+(V (a+t):ℂ)‖*‖radialPotentialState‖ :=
      congrArg (fun x : ℝ => ‖radialFreeState‖+x) (_root_.norm_smul (s^2+(V (a+t):ℂ)) radialPotentialState)
    _ ≤ 1+(‖s‖^2+|V (a+t)|)*1 := add_le_add hF
      (mul_le_mul (by
        have hh := norm_add_le (s^2) (V (a+t):ℂ)
        rw [_root_.norm_pow s 2] at hh
        simpa using hh) hP (norm_nonneg _) (by positivity))
    _ = _ := by ring

noncomputable def physicalRadialPropagator (V : ℝ → ℝ) (s : ℂ) (a X : ℝ) :
    RadialState →L[ℂ] RadialState := propagationSeries (radialStateGenerator V a s) (X-a)

theorem physical_radial_propagator_initial (V : ℝ → ℝ) (s : ℂ) (a : ℝ) :
    physicalRadialPropagator V s a a = ContinuousLinearMap.id ℂ RadialState := by
  simp [physicalRadialPropagator,propagation_series_initial]

theorem physical_radial_propagator_derivative {V : ℝ → ℝ} (hV : Continuous V)
    (s : ℂ) (a X : ℝ) (v : RadialState) :
    HasDerivAt (fun Y => physicalRadialPropagator V s a Y v)
      ((physicalRadialPropagator V s a X v).2,
        (s^2+(V X:ℂ))*(physicalRadialPropagator V s a X v).1) X := by
  have hshift : HasDerivAt (fun Y : ℝ => Y-a) 1 X := (hasDerivAt_id X).sub_const a
  have h0 := propagation_action_derivative (radial_state_generator_continuous hV a s) v (X-a)
  have h : HasDerivAt (fun Y : ℝ => propagationSeries (radialStateGenerator V a s) (Y-a) v)
      (radialStateGenerator V a s (X-a) (propagationSeries (radialStateGenerator V a s) (X-a) v)) X := by
    simpa only [one_smul] using h0.scomp X hshift
  simpa [physicalRadialPropagator,radial_state_generator_apply] using h

end RWZ
