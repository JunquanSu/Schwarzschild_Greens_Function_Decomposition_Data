import RWZ.RightDirectNIAMixedIntegral
import RWZ.ExteriorJostParameter
import RWZ.PhysicalBankMeromorphicFrequency

namespace RWZ.RightJost
open Set Filter Complex ExteriorJost
open scoped Topology

/-- Physical unit outgoing solution, as a function of frequency. -/
theorem value_parameter_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X : ℝ} (hX : 0<X) :
    AnalyticOnNhd ℂ (fun s=>value p ell σ s X) (rayDampingDomain σ) := by
  intro s hs
  have he : (fun z=>value p ell σ z X)=(fun z=>outgoingJost p ell X σ z 0) := by
    funext z
    exact value_eq_outgoing p ell σ z X
  rw [he]
  exact (outgoing_parameter_holomorphic p ell hell hX hσ 0).1 s hs

theorem value_closed_parameter_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X : ℝ} (hX : 0<X) :
    ContinuousOn (fun s=>value p ell σ s X) (closedRayDamping σ) := by
  have he : (fun z=>value p ell σ z X)=(fun z=>outgoingJost p ell X σ z 0) := by
    funext z
    exact value_eq_outgoing p ell σ z X
  rw [he]
  exact (outgoing_closed_parameter_continuous p ell hell hX hσ 0).1

/-- The actual direct component has no ordinary strict-bank poles. -/
theorem direct_parameter_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    AnalyticOnNhd ℂ (fun s=>directSplit p ell σ s X Y) (rayDampingDomain σ) := by
  intro s hs
  have hs0 : s≠0 := by
    intro he
    simp [he,rayDampingDomain,damping] at hs
  have hm : -s∈rayDampingDomain (-σ) := by
    change 0<(damping (-s) (-σ)).re
    rw [opposite_damping]
    exact hs
  have hf := (value_parameter_analytic p ell hell (opposite_direction hσ) (lt_min hX hY)) (-s) hm
  have hg := (value_parameter_analytic p ell hell hσ (X:=max X Y) (lt_max_of_lt_left hX)) s hs
  change AnalyticAt ℂ (fun z=>value p ell (-σ) (-z) (min X Y)*
    value p ell σ z (max X Y)/(-2*z)) s
  exact ((hf.comp analyticAt_id.neg).mul hg).div
    (analyticAt_const.mul analyticAt_id) (mul_ne_zero (by norm_num) hs0)

theorem direct_closed_parameter_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    ContinuousOn (fun s=>directSplit p ell σ s X Y) (closedRayDamping σ) := by
  have hm : MapsTo (fun s : ℂ=> -s) (closedRayDamping σ) (closedRayDamping (-σ)) := by
    intro s hs
    exact ⟨by rw [opposite_damping];exact hs.1,neg_ne_zero.mpr hs.2⟩
  have hf := (value_closed_parameter_continuous p ell hell (opposite_direction hσ)
    (lt_min hX hY)).comp (by fun_prop : ContinuousOn (fun s : ℂ=> -s) _) hm
  have hg := value_closed_parameter_continuous p ell hell hσ (X:=max X Y) (lt_max_of_lt_left hX)
  exact (hf.mul hg).div (by fun_prop) (fun s hs=>mul_ne_zero (by norm_num) hs.2)

noncomputable def directFrequencyIntegrand (p : Parity) (ell : ℕ)
    (σ T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*directSplit p ell σ (-I*k) X Y

theorem actual_direct_bank_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    AnalyticOnNhd ℂ (directFrequencyIntegrand p ell σ T X Y)
      {k : ℂ|0<σ*k.re} := by
  intro k hk
  have hs := (PhysicalBankMeromorphic.physical_k_bank_dictionary σ k).mpr hk
  have hf := (direct_parameter_analytic p ell hell hσ hX hY) _ hs
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ=>Complex.exp (-I*z*(T:ℂ))) k).mul
    (hf.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ=> -I*z) k))

theorem actual_direct_closed_bank_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    ContinuousOn (directFrequencyIntegrand p ell σ T X Y)
      {k : ℂ|0≤σ*k.re ∧ k≠0} := by
  have hm : MapsTo (fun k : ℂ=> -I*k) {k : ℂ|0≤σ*k.re ∧ k≠0}
      (closedRayDamping σ) := by
    intro k hk
    refine ⟨?_,mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk.2⟩
    have he : damping (-I*k) σ=(σ:ℂ)*k := by unfold damping speed;ring_nf;simp
    change 0≤(damping (-I*k) σ).re
    rw [he]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hk.1
  exact (by fun_prop : ContinuousOn (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))) _).mul
    ((direct_closed_parameter_continuous p ell hell hσ hX hY).comp (by fun_prop) hm)

end RWZ.RightJost
