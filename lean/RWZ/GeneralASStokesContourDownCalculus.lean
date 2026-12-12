import RWZ.GeneralASStokesContourDownBounds

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

theorem gasc_down_analytic (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) (t:ℝ) :
    AnalyticAt ℂ (gascDown ell σ t) (waeAS ell) := by
  have ha := descent_parameter_holomorphic .axial ell hell (by norm_num : (0:ℝ)<1)
    (bank_derivative_admissible hσ) t (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ha
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ha
  exact h0.prod (analyticAt_id.neg.mul h1)

theorem gasc_down_rows (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) (t:ℝ) :
    HasDerivAt (fun u => (gascDown ell σ u s).1)
      (-ExteriorJost.speed σ*(gascDown ell σ t s).2) t ∧
    HasDerivAt (fun u => (gascDown ell σ u s).2)
      (-ExteriorJost.speed σ*(s^2+descentPotential .axial ell 1 bankDerivativeHeight σ t)*
        (gascDown ell σ t s).1) t := by
  have hh := descent_state_derivative .axial ell hell (by norm_num : (0:ℝ)<1)
    bankDerivativeHeight bankDerivativeTilt σ s t
  have h0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh
  have h1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hh
  constructor
  · convert h0 using 1
    dsimp [gascDown,descentK]
    ring
  · convert h1.const_mul (-s) using 1
    dsimp [gascDown,descentK,descentWeight]
    field_simp [hs]
    <;> ring

theorem gasc_down_continuous (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) :
    Continuous (fun t => gascDown ell σ t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((gasc_down_rows ell hell hσ hs t).1.prodMk (gasc_down_rows ell hell hσ hs t).2).continuousAt

theorem gasc_down_initial (ell:ℕ) (hell:2≤ell) {σ:ℝ} {s:ℂ} (hs:s≠0) :
    gascDown ell σ 0 s=(gascFar ell σ 0 s,gascFarPrime ell σ 0 s) := by
  unfold gascDown
  rw [descent_initial,farState]
  apply Prod.ext
  · rfl
  · dsimp only [Prod.snd]
    change (-s)*(gascFarPrime ell σ 0 s/(-s))=gascFarPrime ell σ 0 s
    field_simp [hs]

theorem gasc_down_anchor (ell:ℕ) (hell:2≤ell) (σ:ℝ) (s:ℂ) :
    gascDown ell σ bankDerivativeHeight s=bankDerivativeUPState .axial ell σ s 1 := by
  simp only [bankDerivativeUPState,physical_radial_propagator_initial,ContinuousLinearMap.id_apply]
  rfl

noncomputable def gascDownPairW (ell:ℕ) (σ:ℝ) (s:ℂ) (t:ℝ) : ℂ :=
  wronskian (gascDown ell σ t (waeAS ell)).1 (gascDown ell σ t (waeAS ell)).2
    (gascDown ell σ t s).1 (gascDown ell σ t s).2
noncomputable def gascDownJetW (ell:ℕ) (σ t:ℝ) : ℂ :=
  wronskian (gascDown ell σ t (waeAS ell)).1 (gascDown ell σ t (waeAS ell)).2
    (deriv (gascDown ell σ t) (waeAS ell)).1 (deriv (gascDown ell σ t) (waeAS ell)).2

theorem gasc_down_pair_derivative (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) (t:ℝ) :
    HasDerivAt (gascDownPairW ell σ s)
      (-ExteriorJost.speed σ*(s^2-(waeAS ell)^2)*
        ((gascDown ell σ t (waeAS ell)).1*(gascDown ell σ t s).1)) t := by
  have h0 := gasc_down_rows ell hell hσ (wae_as_nonzero ell hell) t
  have h1 := gasc_down_rows ell hell hσ hs t
  convert (h0.1.mul h1.2).sub (h1.1.mul h0.2) using 1
  dsimp [wronskian]
  ring

theorem gasc_down_frequency_derivative (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) (t:ℝ) :
    HasDerivAt (fun s => gascDownPairW ell σ s t) (gascDownJetW ell σ t) (waeAS ell) := by
  have ha := (gasc_down_analytic ell hell hσ t).differentiableAt.hasDerivAt
  have hh := strength_derivative_state_W (hasDerivAt_const (waeAS ell) (gascDown ell σ t (waeAS ell))) ha
  convert hh using 1
  simp [wronskian,gascDownJetW]

theorem gasc_down_far_jet (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    gascDownJetW ell σ 0=gascFarJetW ell σ 0 := by
  have he : (fun s => gascDown ell σ 0 s) =ᶠ[𝓝 (waeAS ell)]
      (fun s => (gascFar ell σ 0 s,gascFarPrime ell σ 0 s)) := by
    filter_upwards [eventually_ne_nhds (wae_as_nonzero ell hell)] with s hs
    exact gasc_down_initial ell hell hs
  have ha := far_parameter_holomorphic .axial ell hell (bank_derivative_admissible hσ) 0
  have h0 := (ha.1 (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))).differentiableAt.hasDerivAt
  have h1 := (ha.2 (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))).differentiableAt.hasDerivAt
  have hd := ((h0.prodMk h1).congr_of_eventuallyEq he).deriv
  rw [gascDownJetW,gasc_down_initial ell hell (wae_as_nonzero ell hell),hd]
  rfl


end RWZ
