import RWZ.FrequencyContourMeromorphicHorizon

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- Actual horizon and analytically descended UP, with the physical
Wronskian order H U_X - U H_X at a fixed real reference point. -/
noncomputable def germW (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  (ContinuedUP.incoming p ell hell s).value 0 * (bankDerivativeUPState p ell σ s 0).2 -
    (bankDerivativeUPState p ell σ s 0).1 * deriv (ContinuedUP.incoming p ell hell s).value 0

theorem actual_germW_meromorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    MeromorphicAt (germW p ell hell σ) (-(ν:ℂ)) := by
  have hh := actual_horizon_rows_meromorphic p ell hell hν 0
  have hu := actual_UP_germ_analytic p ell hell hσ hν 0
  have h0 := (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hu).meromorphicAt
  have h1 := (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hu).meromorphicAt
  exact (hh.1.mul' h1).sub' (h0.mul' hh.2)

theorem actual_germW_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    germW p ell hell σ =ᶠ[𝓝[rayDampingDomain σ] (-(ν:ℂ))]
      ContinuedUP.fullW p ell hell σ := by
  filter_upwards [actual_UP_germ_overlap p ell hell hσ hν 0] with s hs
  rw [ContinuedUP.fullW_at p ell hell σ s 0]
  unfold germW
  rw [hs]
  rfl

/-- Arbitrarily high actual nonzero points, supplied by the physical
closed-RHP energy theorem, in BOTH connected strict banks. -/
theorem actual_nonzero_witness (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {A : ℝ} (hA : 0 < A) :
    ∃ s ∈ rayDampingDomain σ, s.re = A ∧ ContinuedUP.fullW p ell hell σ s ≠ 0 := by
  let a : ℂ := (A:ℂ)-speed σ
  have ha : a ∈ rayDampingDomain σ := by
    rcases hσ with rfl|rfl <;>
      norm_num [a,rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]
  have har : a.re=A := by simp [a,speed,Complex.mul_re]
  have ha0 : a ≠ 0 := by
    intro he
    have hz := congrArg Complex.re he
    rw [har] at hz
    exact hA.ne' (by simpa using hz)
  exact ⟨a,ha,har,ContinuedUP.fullW_closed_nonzero p ell hell hσ
    (by rw [har]; exact hA.le) ha0 ha.le⟩

theorem actual_strict_W_not_locally_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    ¬ ∀ᶠ s in 𝓝 s0, ContinuedUP.fullW p ell hell σ s = 0 := by
  intro hz
  obtain ⟨a,ha,_,hWa⟩ := actual_nonzero_witness p ell hell hσ (by norm_num : (0:ℝ)<1)
  exact hWa ((PhysicalIncidence.fullW_strict_analytic p ell hell hσ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (exterior_parity_domain_preconnected σ) hs0 hz ha)

/-- A zero germ on the cut would give an open zero patch in the genuine
strict bank, contradicting global analytic uniqueness and actual nonzero W.
No nonzero value of the cleared W at the cut center is assumed. -/
theorem actual_germW_not_locally_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ¬ ∀ᶠ s in 𝓝[≠] (-(ν:ℂ)), germW p ell hell σ s = 0 := by
  intro hz
  have hb0 : -(ν:ℂ) ∉ rayDampingDomain σ := by
    simp [rayDampingDomain,damping,speed,Complex.mul_re]
  have hz' : ∀ᶠ s in 𝓝 (-(ν:ℂ)), s ∈ rayDampingDomain σ →
      ContinuedUP.fullW p ell hell σ s = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hz,
      eventually_nhdsWithin_iff.mp (actual_germW_overlap p ell hell hσ hν)] with s hs he hsd
    rw [←he hsd]
    exact hs (by intro heq; subst s; exact hb0 hsd)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hz'
  have ht := strict_approach_tendsto σ (-(ν:ℂ))
  obtain ⟨j,hj⟩ := (ht.eventually (ball_mem_nhds _ hr)).exists
  let b := strictApproach σ (-(ν:ℂ)) j
  have hbd : b ∈ rayDampingDomain σ := strict_approach_mem hσ
    (by simp [damping,speed,Complex.mul_re]) j
  apply actual_strict_W_not_locally_zero p ell hell hσ hbd
  have hnb := (isOpen_ball.inter (ray_damping_domain_open σ)).mem_nhds ⟨hj,hbd⟩
  filter_upwards [hnb] with s hs
  exact hrb hs.1 hs.2

theorem actual_germW_isolated (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ s in 𝓝[≠] (-(ν:ℂ)), germW p ell hell σ s ≠ 0 :=
  ((actual_germW_meromorphic p ell hell hσ hν).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (actual_germW_not_locally_zero p ell hell hσ hν)

/-- An actual analytic cleared W with finite vanishing order; its value
at the center is deliberately allowed to vanish. -/
theorem actual_cleared_W_finite_order (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∃ (m n : ℕ) (a : ℂ → ℂ), AnalyticAt ℂ a (-(ν:ℂ)) ∧ a (-(ν:ℂ)) ≠ 0 ∧
      ∀ᶠ s in 𝓝 (-(ν:ℂ)), (s+(ν:ℂ))^m * germW p ell hell σ s = (s+(ν:ℂ))^n * a s := by
  obtain ⟨m,hm⟩ := actual_germW_meromorphic p ell hell hσ hν
  have hnot : ¬ ∀ᶠ s in 𝓝 (-(ν:ℂ)), (s-(-(ν:ℂ)))^m • germW p ell hell σ s = 0 := by
    intro hz
    apply actual_germW_not_locally_zero p ell hell hσ hν
    filter_upwards [nhdsWithin_le_nhds hz,self_mem_nhdsWithin] with s hs hne
    exact (smul_eq_zero_iff_right (pow_ne_zero m (sub_ne_zero.mpr hne))).mp hs
  obtain ⟨n,a,ha,han,he⟩ := hm.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  exact ⟨m,n,a,ha,han,by simpa only [sub_neg_eq_add,smul_eq_mul] using he⟩

end RWZ.FrequencyContourMeromorphic
