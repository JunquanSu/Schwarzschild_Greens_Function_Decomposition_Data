import RWZ.SpecialFrequencyCHTaylor

namespace RWZ
open Complex Filter Set Finset
open scoped Topology
set_option maxHeartbeats 1600000

noncomputable def chCombination (L : ℝ) (N : ℕ) (X : ℝ) : ℂ :=
  chPhi L X+((-1:ℂ)^N*chDelta L N)*chPositive L X

theorem ch_combination_derivative {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (X : ℝ) :
    HasDerivAt (chCombination L N)
      (deriv (chPhi L) X+((-1:ℂ)^N*chDelta L N)*deriv (chPositive L) X) X :=
  (ch_phi_derivative hL X).differentiableAt.hasDerivAt.add
    ((ch_positive_derivative L X).const_mul _)

theorem ch_combination_equation {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (X : ℝ) :
    HasDerivAt (deriv (chCombination L N))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*chCombination L N X) X := by
  have hd : deriv (chCombination L N) = fun X => deriv (chPhi L) X+
      ((-1:ℂ)^N*chDelta L N)*deriv (chPositive L) X :=
    funext (fun X => (ch_combination_derivative hL N X).deriv)
  rw [hd]
  convert (ch_phi_equation hL X).add ((ch_positive_equation L X).const_mul ((-1:ℂ)^N*chDelta L N)) using 1
  dsimp [chCombination]
  ring

theorem ch_positive_patch {L : ℝ} (hL : 6 ≤ L) (X : ℝ)
    (hX : X < horizonExpansionEnd (physicalRWExpansion L)) :
    chPositive L X = physicalFrobeniusHorizon (physicalRWCoeff L) (darbouxGamma L:ℂ) X ∧
    deriv (chPositive L) X = physicalFrobeniusHorizonState (physicalRWCoeff L) (darbouxGamma L:ℂ) X := by
  let d := physicalRWExpansion L
  have hs : 0 < (darbouxGamma L:ℂ).re := by simpa using special_gamma_positive hL
  have he := continued_horizon_eq_patch d.continuous d.w (horizonExpansionAnchor d)
    (horizonExpansionEnd d) (by dsimp [horizonExpansionAnchor]; linarith)
    (darbouxGamma L:ℂ) d.zero (positive_parameter_nonresonant _ hs).2 d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d) (horizon_expansion_source d)
  have hx : d.R*‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using horizon_expansion_domain d X hX
  have hd := (physical_frobenius_horizon_derivative d.w (darbouxGamma L:ℂ) X d.C_pos d.R_pos d.bound hx).comp_ofReal
  have hh : HasDerivAt (chPositive L) (physicalFrobeniusHorizonState d.w (darbouxGamma L:ℂ) X) X :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds hX] with Y hY
      exact he hY)
  exact ⟨he hX,hh.deriv⟩

theorem ch_reflected_exponential (N : ℕ) (X : ℂ) :
    Complex.exp ((-(N:ℂ)/2)*X)*(-Complex.exp X)^N =
      (-1:ℂ)^N*Complex.exp (((N:ℂ)/2)*X) := by
  rw [show -Complex.exp X = (-1)*Complex.exp X by ring,mul_pow,←Complex.exp_nat_mul]
  calc
    _ = (-1:ℂ)^N*(Complex.exp ((-(N:ℂ)/2)*X)*Complex.exp ((N:ℂ)*X)) := by ring
    _ = _ := by rw [←Complex.exp_add]; congr 2; ring

theorem ch_selected_local_state {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖physicalRWCoeff L j‖ ≤ C*R^j)
    (X : ℝ) (hX : X < 0) (hRz : R*‖-Complex.exp (X:ℂ)‖ < 1) :
    selectionLocalState (physicalRWCoeff L) N X =
      (chPhi L X+((-1:ℂ)^N*chDelta L N)*physicalFrobeniusHorizon (physicalRWCoeff L) ((N:ℂ)/2) X,
       deriv (chPhi L) X+((-1:ℂ)^N*chDelta L N)*physicalFrobeniusHorizonState (physicalRWCoeff L) ((N:ℂ)/2) X) := by
  have hz1 : ‖-Complex.exp (X:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  have hn : (N:ℂ)/2 = (darbouxGamma L:ℂ) := by
    have hh : (N:ℂ) = 2*(darbouxGamma L:ℂ) := by exact_mod_cast hfreq
    rw [hh]
    ring
  have hp0 : chPhi L X = Complex.exp ((-(N:ℂ)/2)*(X:ℂ))*miracleSeed L (-Complex.exp (X:ℂ)) := by
    rw [neg_div,hn]
    exact ch_phi_seed hL X hX
  have hp1 : deriv (chPhi L) X = Complex.exp ((-(N:ℂ)/2)*(X:ℂ))*
      ((-(N:ℂ)/2)*miracleSeed L (-Complex.exp (X:ℂ))+miracleTheta (miracleSeed L) (-Complex.exp (X:ℂ))) := by
    rw [neg_div,hn]
    exact ch_phi_seed_derivative hL X hX
  have he := ch_reflected_exponential N (X:ℂ)
  have heuler : physicalFrobeniusEulerSum (physicalRWCoeff L) ((N:ℂ)/2) 0 (-Complex.exp (X:ℂ)) =
      physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) (-Complex.exp (X:ℂ)) := by
    simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]
  rw [selectionLocalState,ch_selected_sum hL N hN hfreq hC hR hw hRz hz1,
    ch_selected_euler_sum hL N hN hfreq hC hR hw hRz hz1,hp0,hp1,
    physicalFrobeniusHorizon,physicalFrobeniusHorizonState,heuler]
  apply Prod.ext
  · dsimp
    linear_combination chDelta L N*physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) (-Complex.exp (X:ℂ))*he
  · dsimp
    linear_combination chDelta L N*((N:ℂ)/2*physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) (-Complex.exp (X:ℂ))+
      physicalFrobeniusEulerSum (physicalRWCoeff L) ((N:ℂ)/2) 1 (-Complex.exp (X:ℂ)))*he

theorem ch_selected_anchor_state {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    selectionLocalState (physicalRWCoeff L) N (horizonExpansionAnchor (physicalRWExpansion L)) =
      (chCombination L N (horizonExpansionAnchor (physicalRWExpansion L)),
       deriv (chCombination L N) (horizonExpansionAnchor (physicalRWExpansion L))) := by
  let d := physicalRWExpansion L
  let a := horizonExpansionAnchor d
  have ha : a < horizonExpansionEnd d := by dsimp [a,horizonExpansionAnchor]; linarith
  have ha0 : a < 0 := lt_of_lt_of_le ha (min_le_left _ _)
  have hz : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using horizon_expansion_domain d a ha
  have hs := ch_selected_local_state hL N hN hfreq d.C_pos d.R_pos d.bound a ha0 hz
  have hn : (N:ℂ)/2 = (darbouxGamma L:ℂ) := by
    have hh : (N:ℂ) = 2*(darbouxGamma L:ℂ) := by exact_mod_cast hfreq
    rw [hh]
    ring
  rw [hn,←(ch_positive_patch hL a ha).1,←(ch_positive_patch hL a ha).2] at hs
  rw [(ch_combination_derivative hL N a).deriv]
  exact hs

/-- Actual canonical selected finite field; all source bounds and the local
interchange come from the constructed physical expansion and READY packet. -/
theorem ch_actual_field_combination {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    physicalRWLowerASGerm L N X (-(N:ℂ)/2) = chCombination L N X := by
  have hn : (-(N:ℂ)/2)^2 = (darbouxGamma L:ℂ)^2 := by
    have hh : (N:ℂ) = 2*(darbouxGamma L:ℂ) := by exact_mod_cast hfreq
    rw [hh]
    ring
  have hd (Y : ℝ) : HasDerivAt (chCombination L N) (deriv (chCombination L N) Y) Y :=
    (ch_combination_derivative hL N Y).differentiableAt.hasDerivAt
  have he (Y : ℝ) : HasDerivAt (deriv (chCombination L N))
      (((-(N:ℂ)/2)^2+(physicalRW L Y:ℂ))*chCombination L N Y) Y := by
    rw [hn]
    exact ch_combination_equation hL N Y
  have hr := physical_radial_propagator_reproduces (physical_rw_continuous L) (-(N:ℂ)/2)
    (horizonExpansionAnchor (physicalRWExpansion L)) hd he X
  rw [selection_actual_rw_horizon_value hL N hN hfreq X, ch_selected_anchor_state hL N hN hfreq]
  exact congrArg Prod.fst hr

end RWZ
