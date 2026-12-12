import RWZ.GeneralASWalkEvaluationKernelPolar
import RWZ.SpecialFrequencyBankDerivativesUP

namespace RWZ
open Set Filter
open scoped Topology

noncomputable def waeHSecond (ell : ℕ) (X : ℝ) : ℂ → ℂ :=
  removableGerm (fun s => deriv (physicalRWCanonicalHorizon (multipoleL ell) s) X) (waeAS ell)
noncomputable def waeHState (ell : ℕ) (X : ℝ) (s : ℂ) : RadialState :=
  (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X s,waeHSecond ell X s)

theorem wae_hsecond_limit (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    Tendsto (fun s => deriv (physicalRWCanonicalHorizon (multipoleL ell) s) X)
      (𝓝[≠] (waeAS ell)) (𝓝 (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X)) := by
  have h := (continuous_snd.tendsto _).comp (wae_rw_incoming_state_limit ell hell X)
  simpa only [wae_incoming_axial,Function.comp_def] using h

theorem wae_hsecond_meromorphic (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    MeromorphicAt (fun s => deriv (physicalRWCanonicalHorizon (multipoleL ell) s) X) (waeAS ell) := by
  let d := physicalRWExpansion (multipoleL ell)
  have hm := continued_horizon_meromorphic d.continuous d.w (horizonExpansionAnchor d) (removableASIndex ell)
    d.zero (removable_as_index_positive ell hell) d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
  rw [←wae_as_resonant ell] at hm
  have he : (fun s => deriv (physicalRWCanonicalHorizon (multipoleL ell) s) X)=
      fun s => continuedHorizonDerivative d.V d.w (horizonExpansionAnchor d) s X := by
    funext s
    exact (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv
  rw [he]
  exact hm.2

theorem wae_hsecond_zero (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    Tendsto (fun s : ℂ => (s-waeAS ell)*deriv (physicalRWCanonicalHorizon (multipoleL ell) s) X)
      (𝓝[≠] (waeAS ell)) (𝓝 0) := by
  have hs := ((tendsto_id : Tendsto (id : ℂ→ℂ) (𝓝 (waeAS ell)) (𝓝 (waeAS ell))).mono_left
    (nhdsWithin_le_nhds (s:={(waeAS ell)}ᶜ))).sub_const (waeAS ell)
  simpa using hs.mul (wae_hsecond_limit ell hell X)

theorem wae_hstate_analytic (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    AnalyticAt ℂ (waeHState ell X) (waeAS ell) := by
  have h0 := removable_actual_rw_germ_analytic (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X
  rw [←wae_as_resonant ell] at h0
  exact h0.prod (removable_germ_analytic (wae_hsecond_meromorphic ell hell X) (wae_hsecond_zero ell hell X))

theorem wae_hstate_at_AS (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    waeHState ell X (waeAS ell)=(chFiniteField (multipoleL ell) (removableASIndex ell) X,
      deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X) := by
  have hg := removable_germ_limit (wae_hsecond_meromorphic ell hell X) (wae_hsecond_zero ell hell X)
  have hh := tendsto_nhds_unique hg (wae_hsecond_limit ell hell X)
  apply Prod.ext
  · dsimp [waeHState,chFiniteField]
    rw [wae_as_resonant]
  · exact hh

theorem wae_hstate_overlap (ell : ℕ) (hell : 2≤ell) (X : ℝ) {s : ℂ} (hs : s≠waeAS ell) :
    waeHState ell X s=((ContinuedUP.incoming .axial ell hell s).value X,
      deriv (ContinuedUP.incoming .axial ell hell s).value X) := by
  rw [wae_incoming_axial]
  apply Prod.ext
  · exact removable_actual_rw_germ_eq _ _ X (by rwa [←wae_as_resonant ell])
  · exact removable_germ_eq_off_point _ _ hs

theorem wae_tilt_AS_domain (ell : ℕ) (hell : 2≤ell) (σ : ℝ) :
    waeAS ell∈ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  have h := special_gamma_positive (multipole_L_bound ell hell)
  change 0<(ExteriorCollar.damping (waeAS ell) bankDerivativeTilt σ).re
  norm_num [waeAS,ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]
  linarith

theorem wae_up_germ_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    AnalyticAt ℂ (fun s => bankDerivativeUPState p ell σ s X) (waeAS ell) :=
  bank_derivative_UP_analytic p ell hell hσ X _ (wae_tilt_AS_domain ell hell σ)

theorem wae_up_germ_at_AS (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    bankDerivativeUPState p ell σ (waeAS ell) X=ContinuedUP.state p ell σ (waeAS ell) X :=
  bank_derivative_UP_overlap p ell hell hσ (wae_tilt_AS_domain ell hell σ) (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ]) X

theorem wae_up_germ_eventually (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    (fun s => bankDerivativeUPState p ell σ s X)=ᶠ[𝓝[ExteriorJost.rayDampingDomain σ] (waeAS ell)]
      (fun s => ContinuedUP.state p ell σ s X) := by
  have hd : ExteriorCollar.dampingDomain bankDerivativeTilt σ∈𝓝 (waeAS ell) :=
    (ExteriorCollar.damping_domain_open bankDerivativeTilt σ).mem_nhds (wae_tilt_AS_domain ell hell σ)
  filter_upwards [nhdsWithin_le_nhds hd,self_mem_nhdsWithin] with s hsd hs
  have hs0 : s≠0 := by intro he; simp [ExteriorCollar.dampingDomain,ExteriorCollar.damping,he] at hsd
  exact bank_derivative_UP_overlap p ell hell hσ hsd hs0 hs.le X

end RWZ
