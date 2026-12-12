import RWZ.FrequencyContourMeromorphicDenominator

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- The full actual ordinary Green quotient, continued through the chosen
UP analytic germ. Its assigned value at a pole is not a finite part. -/
noncomputable def germGreen (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  (ContinuedUP.incoming p ell hell s).value (min X Y) *
    (bankDerivativeUPState p ell σ s (max X Y)).1 / germW p ell hell σ s

theorem actual_green_germ_meromorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (X Y : ℝ) :
    MeromorphicAt (fun s => germGreen p ell hell σ s X Y) (-(ν:ℂ)) := by
  have hh := (actual_horizon_rows_meromorphic p ell hell hν (min X Y)).1
  have hu := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
    (actual_UP_germ_analytic p ell hell hσ hν (max X Y))
  exact (hh.mul' hu.meromorphicAt).div' (actual_germW_meromorphic p ell hell hσ hν)

/-- A literal finite pole order, for EVERY finite cut frequency, with no
desired nonzero W / obstruction / connection / removability premise. -/
theorem actual_green_finite_pole_order (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (X Y : ℝ) :
    ∃ m : ℕ, AnalyticAt ℂ
      (fun s => (s+(ν:ℂ))^m * germGreen p ell hell σ s X Y) (-(ν:ℂ)) := by
  simpa only [MeromorphicAt,sub_neg_eq_add,smul_eq_mul] using
    actual_green_germ_meromorphic p ell hell hσ hν X Y

/-- ONE actual bank neighborhood works for EVERY source and observer.
The nonzero ordinary W is DERIVED on that punctured neighborhood. -/
theorem actual_bank_neighborhood (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ s in 𝓝[rayDampingDomain σ] (-(ν:ℂ)),
      ContinuedUP.fullW p ell hell σ s ≠ 0 ∧
      (∀ X Y : ℝ, germGreen p ell hell σ s X Y = ContinuedUP.green p ell hell σ s X Y) ∧
      (∀ Y : ℝ, derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Ici Y) Y -
        derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Iic Y) Y = 1) := by
  have hd := (ExteriorCollar.damping_domain_open bankDerivativeTilt σ).mem_nhds
    (nia_tilt_domain hν σ)
  have hw := eventually_nhdsWithin_iff.mp (actual_germW_isolated p ell hell hσ hν)
  have hover := eventually_nhdsWithin_iff.mp (actual_germW_overlap p ell hell hσ hν)
  filter_upwards [nhdsWithin_le_nhds hd,nhdsWithin_le_nhds hw,
    nhdsWithin_le_nhds hover,self_mem_nhdsWithin] with s hsd hw he hs
  have hs0 : s ≠ 0 := by
    intro hz
    simp [ExteriorCollar.dampingDomain,ExteriorCollar.damping,hz] at hsd
  have hsc : s ≠ -(ν:ℂ) := by
    intro hc
    simp [hc,rayDampingDomain,damping,speed,Complex.mul_re] at hs
  have hW : ContinuedUP.fullW p ell hell σ s ≠ 0 := by rw [←he hs]; exact hw hsc
  refine ⟨hW,?_,fun Y => ContinuedUP.green_source_jump p ell hell σ s hW Y⟩
  intro X Y
  unfold germGreen
  rw [bank_derivative_UP_overlap p ell hell hσ hsd hs0 hs.le,he hs,
    ContinuedUP.green_quotient]
  rfl

theorem actual_germW_at_cut (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    germW p ell hell σ (-(ν:ℂ)) = ContinuedUP.fullW p ell hell σ (-(ν:ℂ)) := by
  rw [ContinuedUP.fullW_at p ell hell σ (-(ν:ℂ)) 0]
  unfold germW
  rw [bank_derivative_UP_overlap p ell hell hσ (nia_tilt_domain hν σ)
    (by exact_mod_cast neg_ne_zero.mpr hν.ne') (by simp [damping,speed,Complex.mul_re])]
  rfl

/-- Meromorphic Fourier/Laplace weight changes no local pole framework.
This theorem says nothing about an integral over a frequency contour. -/
theorem actual_weighted_green_meromorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (T X Y : ℝ) :
    MeromorphicAt (fun s => Complex.exp (s*(T:ℂ))*germGreen p ell hell σ s X Y) (-(ν:ℂ)) :=
  (by fun_prop : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(T:ℂ))) (-(ν:ℂ))).meromorphicAt.mul'
    (actual_green_germ_meromorphic p ell hell hσ hν X Y)

end RWZ.FrequencyContourMeromorphic
