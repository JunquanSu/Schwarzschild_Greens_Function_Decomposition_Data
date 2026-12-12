import RWZ.QNMFloquetResiduePhysicalRoot
import RWZ.PhysicalQNMExcitationResidue

namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost
open scoped Topology

/-- The exact signed source+1 residue in s=-ik. It is a two-point
quantity, so it can vanish at a radial node even when fullW has a simple zero. -/
noncomputable def residue (p : Parity) (ell : ℕ) (σ h : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  -gap s*ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y/
    (2*s*deriv (kappa p ell σ h) s)

theorem residue_scalar_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0)
    (hd : deriv (PhysicalIncidence.Ainc p ell hell σ) s≠0) :
    PhysicalIncidence.Aref p ell hell σ s/(-2*s*deriv (PhysicalIncidence.Ainc p ell hell σ) s)=
      -gap s/(2*s*deriv (kappa p ell σ h) s) := by
  have ha := coefficient_nonzero_at_root p ell hell hσ hs h hh hz
  have hr : PhysicalIncidence.Aref p ell hell σ s=1/coefficient p ell hell σ h s := by
    apply (eq_div_iff ha).mpr
    simpa only [mul_comm] using root_reciprocal p ell hell hσ hs h hh hz
  rw [hr,kappa_derivative p ell hell hσ hs h hh hz]
  exact QNMFloquetResidue.source_residue_scalar ((ContinuedUP.strict_subset_closed σ) hs).2
    (gap_nonzero hs) ha hd

/-- Actual green quotient at a generic actual simple incidence zero. The
ONLY pole inputs are zero and simple derivative of the actual Ainc. -/
theorem physical_green_s_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (hs : z∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ z=0)
    (hd : deriv (PhysicalIncidence.Ainc p ell hell σ) z≠0) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-z)*ContinuedUP.green p ell hell σ s X Y)
      (𝓝[≠] z) (𝓝 (residue p ell σ h z X Y)) := by
  have hn := (PhysicalIncidence.H_rows_strict_analytic p ell hell (min X Y) σ hs).1.continuousAt.mul
    (ContinuedUP.value_strict_analytic p ell hell hσ (max X Y) z hs).continuousAt
  have hw := (PhysicalIncidence.fullW_strict_analytic p ell hell hσ z hs).differentiableAt.hasDerivAt
  have hwz := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ
    ((ContinuedUP.strict_subset_closed σ) hs).2).mp hz
  have hwd := source_derivative p ell hell hσ hs hz
  have hwd0 : deriv (ContinuedUP.fullW p ell hell σ) z≠0 := by
    rw [hwd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((ContinuedUP.strict_subset_closed σ) hs).2) hd
  have ht := PhysicalQNMExcitation.simple_quotient_residue hn hw hwz hwd0
  have hc := (PhysicalIncidence.connection_rows p ell hell hσ
    ((ContinuedUP.strict_subset_closed σ) hs).2 hs.le (min X Y)).1
  rw [hz,zero_mul,zero_add] at hc
  have he : ((ContinuedUP.incoming p ell hell z).value (min X Y)*
      ContinuedUP.value p ell σ z (max X Y))/deriv (ContinuedUP.fullW p ell hell σ) z =
      (PhysicalIncidence.Aref p ell hell σ z/(-2*z*deriv (PhysicalIncidence.Ainc p ell hell σ) z))*
        ContinuedUP.value p ell σ z X*ContinuedUP.value p ell σ z Y := by
    rw [hc,hwd]
    rcases le_total X Y with hxy|hyx
    · simp only [min_eq_left hxy,max_eq_right hxy,div_eq_mul_inv]
      ring
    · simp only [min_eq_right hyx,max_eq_left hyx,div_eq_mul_inv]
      ring
  rw [he,residue_scalar_dictionary p ell hell hσ hs h hh hz hd] at ht
  convert ht using 1
  simp only [residue,div_eq_mul_inv]
  ring

/-- The requested dictionary with guards on the physical source W only.
Kappa analyticity/nonzero derivative are conclusions, not premises. -/
theorem physical_fullW_simple_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (hs : z∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : ContinuedUP.fullW p ell hell σ z=0)
    (hd : deriv (ContinuedUP.fullW p ell hell σ) z≠0) (X Y : ℝ) :
    AnalyticAt ℂ (kappa p ell σ h) z ∧ kappa p ell σ h z=0 ∧
      deriv (kappa p ell σ h) z≠0 ∧
      coefficient p ell hell σ h z*PhysicalIncidence.Aref p ell hell σ z=1 ∧
      Tendsto (fun s : ℂ => (s-z)*ContinuedUP.green p ell hell σ s X Y)
        (𝓝[≠] z) (𝓝 (residue p ell σ h z X Y)) := by
  have hi := fullW_simple_to_incidence p ell hell hσ hs hz hd
  have hk := simple_monodromy_zero p ell hell hσ hs h hh hi.1 hi.2
  exact ⟨kappa_analytic p ell hell hσ h hh hs,hk.1,hk.2,
    root_reciprocal p ell hell hσ hs h hh hi.1,
    physical_green_s_residue p ell hell hσ hs h hh hi.1 hi.2 X Y⟩

/-- Nonzero fullW on an actual deleted neighborhood preserves source+1. -/
theorem source_near_simple_zero (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (hs : z∈rayDampingDomain σ)
    (hz : ContinuedUP.fullW p ell hell σ z=0)
    (hd : deriv (ContinuedUP.fullW p ell hell σ) z≠0) (Y : ℝ) :
    ∀ᶠ s : ℂ in 𝓝[≠] z,
      derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Ici Y) Y-
        derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Iic Y) Y=1 := by
  have ht := (PhysicalIncidence.fullW_strict_analytic p ell hell hσ z hs).differentiableAt.hasDerivAt.tendsto_nhdsNE hd
  rw [hz] at ht
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (0:ℂ),w≠0 := self_mem_nhdsWithin
  exact (ht.eventually he).mono (fun s hs => ContinuedUP.green_source_jump p ell hell σ s hs Y)

/-- The physical k-frequency residue includes ds/dk=-i; its value is i Res_s. -/
theorem physical_green_k_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (hs : z∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ z=0)
    (hd : deriv (PhysicalIncidence.Ainc p ell hell σ) z≠0) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*z)*ContinuedUP.green p ell hell σ (-Complex.I*k) X Y)
      (𝓝[≠] (Complex.I*z)) (𝓝 (Complex.I*residue p ell σ h z X Y)) :=
  horizon_residue_s_to_k (fun s => ContinuedUP.green p ell hell σ s X Y) z _
    (physical_green_s_residue p ell hell hσ hs h hh hz hd X Y)

end RWZ.QNMFloquetResiduePhysical
