import RWZ.SpecialFrequencyBankDerivativesUP
import RWZ.PhysicalIncidenceFrequency
import RWZ.ExteriorParityDomain
import RWZ.HorizonDiskBoundsAnalytic
import Mathlib.Analysis.Meromorphic.Order

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- Every negative real sine-lattice point is a POSITIVE horizon index.
This classifies the coefficient resonance, not a zero of the Green W. -/
theorem negative_sine_lattice {ν : ℝ} (hν : 0 < ν)
    (h : Real.sin (2 * Real.pi * (-ν)) = 0) :
    ∃ N : ℕ, 0 < N ∧ (-(ν:ℂ)) = -(N:ℂ)/2 := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp h
  have hnreal : (n:ℝ) = -2*ν := by nlinarith [Real.pi_pos]
  have hnneg : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
  have habs : (n.natAbs:ℝ) = -(n:ℝ) := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (Int.ofNat_natAbs_of_nonpos hnneg.le)
    simpa only [Int.cast_natCast,Int.cast_neg] using hh
  refine ⟨n.natAbs,?_,?_⟩
  · have hp : (0:ℝ) < (n.natAbs:ℝ) := by linarith
    exact_mod_cast hp
  · apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.natCast_re,
      Complex.natCast_im] <;> linarith

/-- BOTH fixed-spatial-coordinate canonical horizon rows are meromorphic
at every finite NIA point; neither obstruction nor W is assumed nonzero. -/
theorem actual_horizon_rows_meromorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    MeromorphicAt (fun s => (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) ∧
    MeromorphicAt (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) := by
  let d := horizonUpperModesExpansion p ell hell
  have he (s : ℂ) : deriv (ContinuedUP.incoming p ell hell s).value X =
      continuedHorizonDerivative d.V d.w (horizonExpansionAnchor d) s X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv
  by_cases hs : Real.sin (2*Real.pi*(-ν)) = 0
  · obtain ⟨N,hN,hNs⟩ := negative_sine_lattice hν hs
    have hm := continued_horizon_meromorphic d.continuous d.w (horizonExpansionAnchor d)
      N d.zero hN d.C_pos d.R_pos d.bound
      (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
    rw [←hNs] at hm
    exact ⟨hm.1,by simpa only [he] using hm.2⟩
  · have ha := horizon_disk_bounds_canonical_state_analytic d X (-(ν:ℂ)) (by simpa using hs)
    have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ha
    have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ha
    exact ⟨h0.meromorphicAt,by simpa only [he] using h1.meromorphicAt⟩

theorem nia_tilt_domain {ν : ℝ} (hν : 0 < ν) (σ : ℝ) :
    -(ν:ℂ) ∈ ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  change 0 < (ExteriorCollar.damping (-(ν:ℂ)) bankDerivativeTilt σ).re
  norm_num [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]
  linarith

/-- Actual continued UP's two physical spatial rows extend analytically
across EVERY negative real frequency on the chosen bank. -/
theorem actual_UP_germ_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    AnalyticAt ℂ (fun s => bankDerivativeUPState p ell σ s X) (-(ν:ℂ)) :=
  bank_derivative_UP_analytic p ell hell hσ X _ (nia_tilt_domain hν σ)

theorem actual_UP_germ_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    (fun s => bankDerivativeUPState p ell σ s X) =ᶠ[𝓝[rayDampingDomain σ] (-(ν:ℂ))]
      (fun s => ContinuedUP.state p ell σ s X) := by
  have hd := (ExteriorCollar.damping_domain_open bankDerivativeTilt σ).mem_nhds
    (nia_tilt_domain hν σ)
  filter_upwards [nhdsWithin_le_nhds hd,self_mem_nhdsWithin] with s hsd hs
  have hs0 : s ≠ 0 := by
    intro he
    simp [ExteriorCollar.dampingDomain,ExteriorCollar.damping,he] at hsd
  exact bank_derivative_UP_overlap p ell hell hσ hsd hs0 hs.le X

end RWZ.FrequencyContourMeromorphic
