import RWZ.SpecialFrequencyStrengthContourDownBounds

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

theorem strength_contour_down_analytic {σ:ℝ} (hσ:σ=1 ∨ σ=-1) (t:ℝ) :
    AnalyticAt ℂ (strengthContourDown σ t) (-4) := by
  have ha := descent_parameter_holomorphic .axial 2 (by norm_num) (by norm_num : (0:ℝ)<1)
    (bank_derivative_admissible hσ) t (-4) (bank_derivative_disk_subset hσ (by simp))
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ha
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ha
  exact h0.prod (analyticAt_id.neg.mul h1)

theorem strength_contour_down_rows {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) (t:ℝ) :
    HasDerivAt (fun u => (strengthContourDown σ u s).1)
      (-ExteriorJost.speed σ*(strengthContourDown σ t s).2) t ∧
    HasDerivAt (fun u => (strengthContourDown σ u s).2)
      (-ExteriorJost.speed σ*(s^2+descentPotential .axial 2 1 bankDerivativeHeight σ t)*
        (strengthContourDown σ t s).1) t := by
  have hh := descent_state_derivative .axial 2 (by norm_num) (by norm_num : (0:ℝ)<1)
    bankDerivativeHeight bankDerivativeTilt σ s t
  have h0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh
  have h1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh
  constructor
  · convert h0 using 1
    dsimp [strengthContourDown,descentK]
    ring
  · convert h1.const_mul (-s) using 1
    dsimp [strengthContourDown,descentK,descentWeight]
    field_simp [hs]
    <;> ring

theorem strength_contour_down_continuous {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) :
    Continuous (fun t => strengthContourDown σ t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((strength_contour_down_rows hσ hs t).1.prodMk (strength_contour_down_rows hσ hs t).2).continuousAt

theorem strength_contour_down_initial {σ:ℝ} {s:ℂ} (hs:s≠0) :
    strengthContourDown σ 0 s=(strengthContourFar σ 0 s,strengthContourFarPrime σ 0 s) := by
  unfold strengthContourDown
  rw [descent_initial,farState]
  apply Prod.ext
  · rfl
  · dsimp only [Prod.snd]
    change (-s)*(strengthContourFarPrime σ 0 s/(-s))=strengthContourFarPrime σ 0 s
    field_simp [hs]

theorem strength_contour_down_anchor (σ:ℝ) (s:ℂ) :
    strengthContourDown σ bankDerivativeHeight s=bankDerivativeUPState .axial 2 σ s 1 := by
  simp only [bankDerivativeUPState,physical_radial_propagator_initial,ContinuousLinearMap.id_apply]
  rfl

noncomputable def strengthContourDownPairW (σ:ℝ) (s:ℂ) (t:ℝ) : ℂ :=
  wronskian (strengthContourDown σ t (-4)).1 (strengthContourDown σ t (-4)).2
    (strengthContourDown σ t s).1 (strengthContourDown σ t s).2
noncomputable def strengthContourDownJetW (σ t:ℝ) : ℂ :=
  wronskian (strengthContourDown σ t (-4)).1 (strengthContourDown σ t (-4)).2
    (deriv (strengthContourDown σ t) (-4)).1 (deriv (strengthContourDown σ t) (-4)).2

theorem strength_contour_down_pair_derivative {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) (t:ℝ) :
    HasDerivAt (strengthContourDownPairW σ s)
      (-ExteriorJost.speed σ*(s^2-16)*
        ((strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1)) t := by
  have h0 := strength_contour_down_rows hσ (by norm_num : (-4:ℂ)≠0) t
  have h1 := strength_contour_down_rows hσ hs t
  convert (h0.1.mul h1.2).sub (h1.1.mul h0.2) using 1
  dsimp [wronskian]
  ring

theorem strength_contour_down_frequency_derivative {σ:ℝ} (hσ:σ=1 ∨ σ=-1) (t:ℝ) :
    HasDerivAt (fun s => strengthContourDownPairW σ s t) (strengthContourDownJetW σ t) (-4) := by
  have ha := (strength_contour_down_analytic hσ t).differentiableAt.hasDerivAt
  have hh := strength_derivative_state_W (hasDerivAt_const (-4:ℂ) (strengthContourDown σ t (-4))) ha
  convert hh using 1
  simp [wronskian,strengthContourDownJetW]

theorem strength_contour_down_far_jet {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    strengthContourDownJetW σ 0=strengthContourFarJetW σ 0 := by
  have he : (fun s => strengthContourDown σ 0 s) =ᶠ[𝓝 (-4:ℂ)]
      (fun s => (strengthContourFar σ 0 s,strengthContourFarPrime σ 0 s)) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-4:ℂ)≠0)] with s hs
    exact strength_contour_down_initial hs
  have ha := far_parameter_holomorphic .axial 2 (by norm_num) (bank_derivative_admissible hσ) 0
  have h0 := (ha.1 (-4) (bank_derivative_disk_subset hσ (by simp))).differentiableAt.hasDerivAt
  have h1 := (ha.2 (-4) (bank_derivative_disk_subset hσ (by simp))).differentiableAt.hasDerivAt
  have hd := ((h0.prodMk h1).congr_of_eventuallyEq he).deriv
  rw [strengthContourDownJetW,strength_contour_down_initial (by norm_num : (-4:ℂ)≠0),hd]
  rfl

theorem strength_contour_down_actual_bank_difference :
    strengthContourDownJetW 1 bankDerivativeHeight-strengthContourDownJetW (-1) bankDerivativeHeight =
      8*Complex.I*(strengthDerivativeActual:ℂ) := by
  have hf (σ:ℝ) : strengthContourDown σ bankDerivativeHeight =
      (fun s=>bankDerivativeUPState .axial 2 σ s 1) := funext (strength_contour_down_anchor σ)
  rw [strengthContourDownJetW,strengthContourDownJetW,hf 1,hf (-1)]
  dsimp only
  rw [bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inl rfl),
    bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inr rfl),
    co_actual_global_state (Or.inl rfl),co_actual_global_state (Or.inr rfl)]
  have hh := strength_derivative_actual_jet_W_global 1
  dsimp [wronskian,strengthDerivativeJet] at hh ⊢
  linear_combination hh

end RWZ
