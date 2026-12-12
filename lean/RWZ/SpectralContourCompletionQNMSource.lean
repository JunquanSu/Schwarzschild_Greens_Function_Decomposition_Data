import RWZ.SpectralContourCompletionResidueCanonical
import RWZ.PhysicalQNMContourActual

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros
open scoped Topology Interval BigOperators

/-- The SAME actual finite-contour coefficient at a proved high root is
its actual source-normalized k residue, for BOTH physical parities.
Any valid clearing witness is allowed; numerator nodes are permitted. -/
theorem actual_plus_QNM_coefficient {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (T X Y : ℝ)
    (ha : kPole ell hell n∈P.F) :
    ordinaryCoefficient P p 1 (Or.inl rfl) T X Y (kPole ell hell n)=
      PhysicalQNMContour.sourceResidueK p ell hell n T X Y := by
  classical
  let a := kPole ell hell n
  let m := ordinaryOrder P p 1 (Or.inl rfl) T X Y a
  let f := ActualFiniteSpectralContour.integrand p ell hell 1 T X Y
  have haR : 0<a.re := hf.physical_frequency_right
  have hm : AnalyticAt ℂ (fun z => (z-a)^(m+1)*f z) a :=
    (actual_ordinary_order_spec P p (Or.inl rfl) T X Y ha (by simpa using haR)).1
  obtain ⟨R,hR,hcircle⟩ := PhysicalQNMContour.actual_root_circle p ell hell n hf T X Y
  obtain ⟨d,hd,hda⟩ := Metric.mem_nhds_iff.mp hm.eventually_analyticAt
  let r := min R (min d (a.re/2))/2
  have hcap : 0<min R (min d (a.re/2)) := lt_min hR (lt_min hd (half_pos haR))
  have hr : 0<r := half_pos hcap
  have hrCap : r<min R (min d (a.re/2)) := half_lt_self hcap
  have hrR : r<R := hrCap.trans_le (min_le_left _ _)
  have hrd : r<d := hrCap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hra : r<a.re/2 := hrCap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hma : AnalyticOnNhd ℂ (fun z => (z-a)^(m+1)*f z) (closedBall a r) :=
    fun z hz => hda (closedBall_subset_ball hrd hz)
  have hC := SpectralContourPole.local_high_cauchy hr hma m
  have hEq : (∮z in C(a,r),((z-a)^(m+1)*f z)/(z-a)^(m+1))=
      (∮z in C(a,r),PhysicalQNMContour.integrand p ell hell T X Y z) := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnorm : ‖z-a‖=r := by simpa only [dist_eq_norm] using mem_sphere.mp hz
    have hza : z-a≠0 := by intro he;rw [he,norm_zero] at hnorm;linarith
    have hre : a.re-z.re≤r := by
      simpa only [Complex.sub_re,norm_sub_rev,hnorm] using Complex.re_le_norm (a-z)
    have hzr : 0<z.re := by linarith
    have hdict : f z=PhysicalQNMContour.integrand p ell hell T X Y z := by
      unfold f ActualFiniteSpectralContour.integrand PhysicalQNMContour.integrand
      rw [bank_kernel_ordinary p ell hell (Or.inl rfl)
        (k_side_frequency (show z∈kSide 1 by simpa [kSide] using hzr)) X Y]
    change ((z-a)^(m+1)*f z)/(z-a)^(m+1)=PhysicalQNMContour.integrand p ell hell T X Y z
    rw [show ((z-a)^(m+1)*f z)/(z-a)^(m+1)=f z by field_simp,hdict]
  have hS := (hcircle r hr hrR).2.2
  have hcoef : (2*Real.pi*I:ℂ)*ordinaryCoefficient P p 1 (Or.inl rfl) T X Y a=
      (2*Real.pi*I:ℂ)*PhysicalQNMContour.sourceResidueK p ell hell n T X Y :=
    hC.symm.trans (hEq.trans hS)
  have hp : (2*Real.pi*I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  exact mul_left_cancel₀ hp hcoef

/-- Automatic high-index physical wrapper. The finite plan membership
is geometric bookkeeping for a term actually present in its finite sum;
no root/simple-W/source matching assertion is a premise. -/
theorem actual_high_plus_QNM_coefficients (ell : ℕ) (hell : 2≤ell) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ (p : Parity) (T X Y c : ℝ)
      (P : ContourPlan ell hell c),kPole ell hell n∈P.F →
      ordinaryCoefficient P p 1 (Or.inl rfl) T X Y (kPole ell hell n)=
        PhysicalQNMContour.sourceResidueK p ell hell n T X Y := by
  obtain ⟨N,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N,fun n hn p T X Y _c P ha => actual_plus_QNM_coefficient P p n (hroots n hn) T X Y ha⟩

end RWZ.SpectralContourCompletion
