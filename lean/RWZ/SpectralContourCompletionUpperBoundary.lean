import RWZ.ActualFiniteSpectralContour

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex ActualFiniteSpectralContour ExteriorJost
open scoped Topology

/-- One actual full Green upper trace, with the correct physical bank
chosen on each nonzero real half-axis. Open UHP values coincide exactly. -/
noncomputable def upperIntegrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ := by
  classical
  exact if 0≤k.re then integrand p ell hell 1 T X Y k else integrand p ell hell (-1) T X Y k

theorem actual_upper_integrand_eq (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hk : 0<k.im) :
    upperIntegrand p ell hell T X Y k=integrand p ell hell 1 T X Y k := by
  unfold upperIntegrand
  split_ifs
  · rfl
  · exact actual_integrand_upper_same p ell hell (-1) 1 T X Y hk

/-- The actual full spectral integrand is analytic at the entire
nonzero CLOSED upper half-plane, including both real-frequency sides.
All closed-frequency W and correct-bank guards are derived. -/
theorem actual_upper_boundary_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hi : 0≤k.im) (hk0 : k≠0) :
    AnalyticAt ℂ (upperIntegrand p ell hell T X Y) k := by
  by_cases hu : 0<k.im
  · have ha := actual_integrand_analytic p ell hell (Or.inl rfl) T X Y (Or.inl hu)
    apply ha.congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds hu)] with z hz
    exact (actual_upper_integrand_eq p ell hell T X Y hz).symm
  have hzi : k.im=0 := le_antisymm (le_of_not_gt hu) hi
  have hkr : k.re≠0 := by
    intro hz
    exact hk0 (Complex.ext hz hzi)
  have hs0 : -I*k≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk0
  have hs : 0≤(-I*k).re := by simpa using hi
  by_cases hr : 0<k.re
  · have hb : -I*k∈rayDampingDomain 1 := (physical_bank_dictionary 1 k).mpr (by simpa using hr)
    have hw := ContinuedUP.fullW_closed_nonzero p ell hell (Or.inl rfl) hs hs0 hb.le
    have ha := actual_integrand_analytic p ell hell (Or.inl rfl) T X Y (Or.inr (Or.inl ⟨by simpa using hr,hw⟩))
    apply ha.congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hr)] with z hz
    exact (if_pos hz.le).symm
  · have hrn : k.re<0 := lt_of_le_of_ne (le_of_not_gt hr) hkr
    have hb : -I*k∈rayDampingDomain (-1) := (physical_bank_dictionary (-1) k).mpr (by simpa using (neg_pos.mpr hrn))
    have hw := ContinuedUP.fullW_closed_nonzero p ell hell (Or.inr rfl) hs hs0 hb.le
    have ha := actual_integrand_analytic p ell hell (Or.inr rfl) T X Y (Or.inr (Or.inl ⟨by simpa using (neg_pos.mpr hrn),hw⟩))
    apply ha.congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_lt_nhds hrn)] with z hz
    exact (if_neg (not_le_of_gt hz)).symm

end RWZ.SpectralContourCompletion
