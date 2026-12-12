import RWZ.StaticResolventLimitLocal

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def staticResolventHorizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s x : ℝ) : ℝ :=
  (canonicalHorizon (staticInfinityExpansion p ell hell) (s:ℂ) x).re

theorem static_resolvent_potential (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (staticInfinityExpansion p ell hell).V = physicalPotential p ell := by cases p <;> rfl

theorem static_resolvent_positive_identification (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) :
    staticResolventHorizon p ell hell s = staticResolventIN (physicalPotential p ell) s := by
  funext x
  unfold staticResolventHorizon staticResolventIN
  have hi : Integrable (staticInfinityExpansion p ell hell).V := by
    rw [static_resolvent_potential]
    exact (physical_potential_properties p ell hell).2.1
  rw [upper_kernel_canonical_eq _ hi _ (by simpa using hs),static_resolvent_potential]

theorem static_resolvent_horizon_positive (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < staticResolventHorizon p ell hell s x := by
  rw [static_resolvent_positive_identification p ell hell hs]
  exact (Real.exp_pos _).trans_le (static_resolvent_in_lower_exp
    (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    (fun y => ((physical_potential_properties p ell hell).2.2 y).le) hs x)

theorem static_resolvent_horizon_cast (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    complexHorizonIN (physicalPotential p ell) (s:ℂ) x = (staticResolventHorizon p ell hell s x:ℂ) := by
  rw [static_resolvent_positive_identification p ell hell hs]
  exact static_resolvent_in_real (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
    (fun y => ((physical_potential_properties p ell hell).2.2 y).le) hs x

theorem static_resolvent_horizon_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) :
    (∀ x, DifferentiableAt ℝ (staticResolventHorizon p ell hell s) x) ∧
      (∀ x, HasDerivAt (deriv (staticResolventHorizon p ell hell s))
        ((s^2+physicalPotential p ell x)*staticResolventHorizon p ell hell s x) x) := by
  apply static_infinity_real_state (static_resolvent_horizon_cast p ell hell hs)
  · intro x
    exact (GreenKernel.Volt.in_derivative (by simpa using hs.le)
      (Complex.ofReal_ne_zero.mpr hs.ne') (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1 x).differentiableAt.hasDerivAt
  · intro x
    simpa only [Complex.ofReal_add,Complex.ofReal_pow] using
      GreenKernel.Volt.in_second_derivative (by simpa using hs.le)
        (Complex.ofReal_ne_zero.mpr hs.ne') (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 x

theorem static_resolvent_horizon_local_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    Tendsto (fun s => staticResolventHorizon p ell hell s x) (𝓝 (0:ℝ))
      (𝓝 (staticInfinityHorizon p ell x)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((static_resolvent_canonical_zero_limit (staticInfinityExpansion p ell hell) x).comp
      (Complex.continuous_ofReal.tendsto (0:ℝ)))
  simpa only [staticResolventHorizon,Complex.ofReal_zero,static_infinity_actual_horizon,Complex.ofReal_re] using h

theorem static_resolvent_real_limits {f : ℝ → ℂ} {P : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hf : ∀ x, f x = (P x:ℂ)) (hd : ∀ x, DifferentiableAt ℝ P x)
    (hu : Tendsto f l (𝓝 (a:ℂ))) (hdu : Tendsto (deriv f) l (𝓝 (b:ℂ))) :
    Tendsto P l (𝓝 a) ∧ Tendsto (deriv P) l (𝓝 b) := by
  have he : f = fun x => (P x:ℂ) := funext hf
  have hde : deriv f = fun x => ((deriv P x:ℝ):ℂ) := by
    rw [he]
    exact funext (fun x => (hd x).hasDerivAt.ofReal_comp.deriv)
  have h1 := Complex.continuous_re.continuousAt.tendsto.comp hu
  have h2 := Complex.continuous_re.continuousAt.tendsto.comp hdu
  rw [hde] at h2
  simp only [he,Function.comp_def,Complex.ofReal_re] at h1 h2
  exact ⟨h1,h2⟩

theorem static_resolvent_horizon_left_decay (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (staticResolventHorizon p ell hell s) atBot (𝓝 0) ∧
      Tendsto (deriv (staticResolventHorizon p ell hell s)) atBot (𝓝 0) := by
  have hz : 0 < (s:ℂ).re := by simpa using hs
  have hu := GreenKernel.Volt.inClassical_decay hz
    (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
  exact static_resolvent_real_limits (static_resolvent_horizon_cast p ell hell hs)
    (static_resolvent_horizon_state p ell hell hs).1 (by simpa using hu.1) (by simpa using hu.2)

theorem static_resolvent_static_left_unit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (staticInfinityHorizon p ell) atBot (𝓝 1) ∧
      Tendsto (deriv (staticInfinityHorizon p ell)) atBot (𝓝 0) := by
  have hu := static_horizon_canonical_zero_unit_state (staticInfinityExpansion p ell hell)
  exact static_resolvent_real_limits (static_infinity_actual_horizon p ell hell)
    (static_infinity_horizon_state p ell hell).1 hu.1 hu.2

theorem static_resolvent_actual_ratio_monotone (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℝ} (hs : 0 < s) :
    Monotone (fun x => staticResolventHorizon p ell hell s x/staticInfinityHorizon p ell x) := by
  apply static_resolvent_ratio_monotone s
    (fun x => lt_of_lt_of_le (pow_pos (lt_trans zero_lt_one (exterior_rho_gt_one x)) _)
      (static_infinity_horizon_ge_cube p ell hell x)) (static_resolvent_horizon_positive p ell hell hs)
    (fun x => ((static_infinity_horizon_state p ell hell).1 x).hasDerivAt)
    (static_infinity_horizon_state p ell hell).2
    (fun x => ((static_resolvent_horizon_state p ell hell hs).1 x).hasDerivAt)
    (static_resolvent_horizon_state p ell hell hs).2
    (static_resolvent_static_left_unit p ell hell).1 (static_resolvent_static_left_unit p ell hell).2
    (static_resolvent_horizon_left_decay p ell hell hs).1 (static_resolvent_horizon_left_decay p ell hell hs).2

end RWZ
