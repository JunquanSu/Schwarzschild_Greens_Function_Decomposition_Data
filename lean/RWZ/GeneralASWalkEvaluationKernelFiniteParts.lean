import RWZ.GeneralASWalkEvaluationKernelGerms
import RWZ.GeneralASWalkEvaluationKernelPole

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def waeWGerm (ell : ℕ) (σ : ℝ) (s : ℂ) : ℂ :=
  wronskian (waeHState ell 0 s).1 (waeHState ell 0 s).2
    (bankDerivativeUPState .axial ell σ s 0).1 (bankDerivativeUPState .axial ell σ s 0).2

theorem wae_wgerm_analytic (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticAt ℂ (waeWGerm ell σ) (waeAS ell) := by
  have hH := wae_hstate_analytic ell hell 0
  have hU := wae_up_germ_analytic .axial ell hell hσ 0
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have u0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hU
  have u1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hU
  exact (h0.mul u1).sub (u0.mul h1)

theorem wae_wgerm_at_AS (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    waeWGerm ell σ (waeAS ell)=(ghcActualW ell:ℂ) := by
  rw [waeWGerm,wae_hstate_at_AS ell hell,wae_up_germ_at_AS .axial ell hell hσ]
  exact ghc_actual_wronskian ell hell hσ 0

theorem wae_bank_point_ne_AS (ell : ℕ) {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) : s≠waeAS ell := by
  intro he
  subst s
  simp [waeAS,rayDampingDomain,damping,speed,Complex.mul_re] at hs

theorem wae_wgerm_eventually (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    waeWGerm ell σ=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)]
      (fun s => ContinuedUP.fullW .axial ell hell σ s) := by
  filter_upwards [wae_up_germ_eventually .axial ell hell hσ 0,self_mem_nhdsWithin] with s hU hs
  rw [waeWGerm,wae_hstate_overlap ell hell 0 (wae_bank_point_ne_AS ell hs),hU,
    ContinuedUP.fullW_at .axial ell hell σ s 0]
  rfl

/-- Actual filled analytic scaled polar numerator. The polar UP germ,
frequency dependence of the denominator, and all curvature are retained. -/
noncomputable def waePolarNumerator (ell : ℕ) (σ : ℝ) (X Y : ℝ) (s : ℂ) : ℂ :=
  ((waeHState ell (min X Y) s).2+physicalDarbouxU (multipoleL ell) (min X Y)*
    (waeHState ell (min X Y) s).1)*(bankDerivativeUPState .polar ell σ s (max X Y)).1/waeWGerm ell σ s

theorem wae_polar_numerator_analytic (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    AnalyticAt ℂ (waePolarNumerator ell σ X Y) (waeAS ell) := by
  have hH := wae_hstate_analytic ell hell (min X Y)
  have hU := wae_up_germ_analytic .polar ell hell hσ (max X Y)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have u0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hU
  apply ((h1.add (analyticAt_const.mul h0)).mul u0).div (wae_wgerm_analytic ell hell hσ)
  rw [wae_wgerm_at_AS ell hell hσ]
  exact Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)

theorem wae_polar_numerator_at_AS (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    waePolarNumerator ell σ X Y (waeAS ell)=waeZResidue ell X Y := by
  rw [waePolarNumerator,wae_hstate_at_AS ell hell,wae_up_germ_at_AS .polar ell hell hσ,
    wae_zup_global ell hell hσ,wae_wgerm_at_AS ell hell hσ,wae_DF ell hell]
  rfl

theorem wae_polar_numerator_eventually (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    waePolarNumerator ell σ X Y=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)]
      (fun s => (s-waeAS ell)*ContinuedUP.green .polar ell hell σ s X Y) := by
  filter_upwards [wae_up_germ_eventually .polar ell hell hσ (max X Y),
    wae_wgerm_eventually ell hell hσ,self_mem_nhdsWithin] with s hU hW hs
  rw [waePolarNumerator,wae_hstate_overlap ell hell (min X Y) (wae_bank_point_ne_AS ell hs),hU,hW,
    ←wae_incoming_parity ell hell hσ (min X Y) hs,ContinuedUP.green_quotient,wae_W_parity ell hell hσ hs]
  dsimp [waeAS,ContinuedUP.value]
  ring

noncomputable def waePolarFinitePart (ell : ℕ) (σ : ℝ) (X Y : ℝ) : ℂ :=
  deriv (waePolarNumerator ell σ X Y) (waeAS ell)

/-- Unconditional actual finite part on either bank, all integer ell>=2.
There is no assumed bank derivative, no assumed value, and no distinction
claim between the two bank derivatives. -/
theorem wae_polar_finite_part (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .polar ell hell σ s X Y-waeZResidue ell X Y/(s-waeAS ell))
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (waePolarFinitePart ell σ X Y)) := by
  have hd := (wae_polar_numerator_analytic ell hell hσ X Y).differentiableAt.hasDerivAt
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (wae_bank_le_punctured ell σ)
  simp only [slope_fun_def_field,wae_polar_numerator_at_AS ell hell hσ X Y] at ht
  apply ht.congr'
  filter_upwards [wae_polar_numerator_eventually ell hell hσ X Y,self_mem_nhdsWithin] with s hA hs
  have hn : s-waeAS ell≠0 := sub_ne_zero.mpr (wae_bank_point_ne_AS ell hs)
  rw [hA]
  field_simp [hn]
  <;> ring

theorem wae_polar_both_finite_parts (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .polar ell hell 1 s X Y-waeZResidue ell X Y/(s-waeAS ell))
      (𝓝[rayDampingDomain 1] (waeAS ell)) (𝓝 (waePolarFinitePart ell 1 X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .polar ell hell (-1) s X Y-waeZResidue ell X Y/(s-waeAS ell))
      (𝓝[rayDampingDomain (-1)] (waeAS ell)) (𝓝 (waePolarFinitePart ell (-1) X Y)) :=
  ⟨wae_polar_finite_part ell hell (Or.inl rfl) X Y,wae_polar_finite_part ell hell (Or.inr rfl) X Y⟩

/-- An explicit genuine simple-pole germ for the ACTUAL whole bank kernel:
analytic numerator, nonzero center and proved equality off the center. -/
theorem wae_polar_simple_pole_germ (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    ∃ A : ℂ→ℂ, AnalyticAt ℂ A (waeAS ell) ∧ A (waeAS ell)=waeZResidue ell X Y ∧
      waeZResidue ell X Y≠0 ∧
      (fun s => ContinuedUP.green .polar ell hell σ s X Y)=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)]
        (fun s => A s/(s-waeAS ell)) := by
  refine ⟨waePolarNumerator ell σ X Y,wae_polar_numerator_analytic ell hell hσ X Y,
    wae_polar_numerator_at_AS ell hell hσ X Y,wae_polar_residue_nonzero ell hell X Y,?_⟩
  filter_upwards [wae_polar_numerator_eventually ell hell hσ X Y,self_mem_nhdsWithin] with s hA hs
  apply (eq_div_iff (sub_ne_zero.mpr (wae_bank_point_ne_AS ell hs))).mpr
  rw [hA]
  ring

noncomputable def waeRWGerm (ell : ℕ) (σ : ℝ) (X Y : ℝ) (s : ℂ) : ℂ :=
  (waeHState ell (min X Y) s).1*(bankDerivativeUPState .axial ell σ s (max X Y)).1/waeWGerm ell σ s

theorem wae_rw_germ_analytic (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    AnalyticAt ℂ (waeRWGerm ell σ X Y) (waeAS ell) := by
  have hH := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (wae_hstate_analytic ell hell (min X Y))
  have hU := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (wae_up_germ_analytic .axial ell hell hσ (max X Y))
  apply (hH.mul hU).div (wae_wgerm_analytic ell hell hσ)
  rw [wae_wgerm_at_AS ell hell hσ]
  exact Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)

theorem wae_rw_germ_at_AS (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    waeRWGerm ell σ X Y (waeAS ell)=waeRWValue ell X Y := by
  rw [waeRWGerm,wae_hstate_at_AS ell hell,wae_up_germ_at_AS .axial ell hell hσ]
  have hu := as_outgoing_actual_global_state ell hell hσ (max X Y)
  change ContinuedUP.state .axial ell σ (waeAS ell) (max X Y)=_ at hu
  rw [hu,wae_wgerm_at_AS ell hell hσ]
  rfl

theorem wae_rw_germ_eventually (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    waeRWGerm ell σ X Y=ᶠ[𝓝[rayDampingDomain σ] (waeAS ell)]
      (fun s => ContinuedUP.green .axial ell hell σ s X Y) := by
  filter_upwards [wae_up_germ_eventually .axial ell hell hσ (max X Y),
    wae_wgerm_eventually ell hell hσ,self_mem_nhdsWithin] with s hU hW hs
  rw [waeRWGerm,wae_hstate_overlap ell hell (min X Y) (wae_bank_point_ne_AS ell hs),hU,hW,
    ContinuedUP.green_quotient]
  rfl

theorem wae_rw_frequency_derivative (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => (ContinuedUP.green .axial ell hell σ s X Y-waeRWValue ell X Y)/(s-waeAS ell))
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (deriv (waeRWGerm ell σ X Y) (waeAS ell))) := by
  have hd := (wae_rw_germ_analytic ell hell hσ X Y).differentiableAt.hasDerivAt
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (wae_bank_le_punctured ell σ)
  simp only [slope_fun_def_field,wae_rw_germ_at_AS ell hell hσ X Y] at ht
  apply ht.congr'
  filter_upwards [wae_rw_germ_eventually ell hell hσ X Y] with s hs
  rw [hs]

end RWZ
