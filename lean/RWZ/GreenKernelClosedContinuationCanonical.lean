import RWZ.GreenKernelClosedContinuationState
import RWZ.HorizonSplitResidueAnalytic
import RWZ.PhysicalUpperKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine parameter approach to the canonical real-frequency value.
Local analyticity is derived from the actual Frobenius coefficients and
finite propagator. Closed continuity of the SAME Volterra IN and the
existing open identity then determine the boundary value, not vice versa.
-/
namespace RWZ.GreenKernel.ClosedContinuation
open Set Filter MeasureTheory Metric Finset
open scoped Topology
set_option maxHeartbeats 1000000

theorem strip_nonresonant (s : ℂ) (hs : -(1/4:ℝ) < s.re) : HorizonNonresonant s := by
  intro j hj he
  have hr := congrArg Complex.re he
  have hjr : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  simp [Complex.add_re,Complex.mul_re] at hr
  linarith

theorem closed_nonresonant (s : ℂ) (hs : 0 ≤ s.re) : HorizonNonresonant s :=
  strip_nonresonant s (by linarith)

theorem strip_coeff_uniform (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (s0 : ℂ) (hs0 : -(1/4:ℝ) < s0.re) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝 s0, ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  let S := ‖s0‖+1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*S+C+1)
  let P := 1+∑ l ∈ range M, (‖physicalFrobeniusCoeff w s0 l‖+1)/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (by positivity) (pow_pos hR l).le)
  have hfinite : ∀ᶠ s in 𝓝 s0, ∀ l ∈ range M,
      ‖physicalFrobeniusCoeff w s l‖ ≤ P*R^l := by
    rw [eventually_all_finset]
    intro l hl
    have hcont := (physical_frobenius_coeff_analytic w l s0
      (fun j hj _ => strip_nonresonant s0 hs0 j hj)).continuousAt.norm
    have hb := hcont.eventually (eventually_lt_nhds (lt_add_one ‖physicalFrobeniusCoeff w s0 l‖))
    filter_upwards [hb] with s hs
    have hp := single_le_sum (fun l (_ : l ∈ range M) =>
      div_nonneg (show 0 ≤ ‖physicalFrobeniusCoeff w s0 l‖+1 by positivity) (pow_pos hR l).le) hl
    have he : ‖physicalFrobeniusCoeff w s0 l‖+1 ≤ P*R^l := by
      apply (div_le_iff₀ (pow_pos hR l)).mp
      dsimp [P]
      linarith
    exact hs.le.trans he
  have hS : ∀ᶠ s in 𝓝 s0, ‖s‖ ≤ S :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one ‖s0‖))).mono (fun _ h => h.le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  filter_upwards [hfinite,hS] with s hf hs
  apply physical_frobenius_uniform_tail w _ s M hC hR (le_trans zero_le_one hP) hs hM hw
  · intro l hl
    exact hf l (mem_range.mpr hl)
  · intro m hm
    have h := physical_frobenius_regularized_recurrence w s (s-1) hm
    simpa only [sub_sub_cancel,one_mul] using h

theorem strip_euler_analytic (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1)
    (s0 : ℂ) (hs0 : -(1/4:ℝ) < s0.re) :
    AnalyticAt ℂ (fun s => physicalFrobeniusEulerSum w s k z) s0 := by
  obtain ⟨P,hP,hb⟩ := strip_coeff_uniform w hC hR hw s0 hs0
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hb
  let U : Set ℂ := ball s0 δ ∩ {s | -(1/4:ℝ) < s.re}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hsU : s0 ∈ U := ⟨mem_ball_self hδ,hs0⟩
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (m : ℕ) (s : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m)
    (fun m s hs => (((physical_frobenius_coeff_analytic w m s
      (fun j hj _ => strip_nonresonant s hs.2 j hj)).differentiableAt.const_mul ((m:ℂ)^k)).mul_const
      (z^m)).differentiableWithinAt) hU
    (fun m s hs => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hδb hs.1 m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
  exact hd.analyticOnNhd hU s0 hsU

/-- Actual finite-X canonical state is analytic near the imaginary axis.
This follows from primitive expansion data; no canonical continuity or
Volterra identification is an input. -/
theorem canonical_state_strip_analytic (d : PhysicalHorizonExpansion) (X : ℝ)
    (s0 : ℂ) (hs0 : -(1/4:ℝ) < s0.re) :
    AnalyticAt ℂ (fun s => canonicalHorizonState d s X) s0 := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    have h := horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
    simpa [Complex.norm_exp] using h
  have hF := strip_euler_analytic d.w d.C_pos d.R_pos d.bound 0 ha s0 hs0
  have hG := strip_euler_analytic d.w d.C_pos d.R_pos d.bound 1 ha s0 hs0
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(a:ℂ))) s0 := by fun_prop
  have hH : AnalyticAt ℂ (fun s => physicalFrobeniusHorizon d.w s a) s0 := hp.mul hF
  have hJ : AnalyticAt ℂ (fun s => physicalFrobeniusHorizonState d.w s a) s0 :=
    hp.mul ((analyticAt_id.mul hF).add hG)
  have hP := physical_radial_propagator_entire d.continuous a X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator d.V s a X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  have h1 := (hc (1,0)).analyticAt s0
  have h2 := (hc (0,1)).analyticAt s0
  have h := (hH.smul h1).add (hJ.smul h2)
  convert h using 1
  funext s
  exact physical_radial_propagator_columns d.V s a X _ _

theorem canonical_strip_analytic (d : PhysicalHorizonExpansion) (X : ℝ)
    (s0 : ℂ) (hs0 : -(1/4:ℝ) < s0.re) :
    AnalyticAt ℂ (fun s => canonicalHorizon d s X) s0 :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (canonicalHorizonState d s0 X)).comp
    (f := fun s : ℂ => canonicalHorizonState d s X)
    (canonical_state_strip_analytic d X s0 hs0)

/-- A genuine interior sequence, not assigned imaginary-axis values. -/
noncomputable def rightApproach (s : ℂ) (n : ℕ) : ℂ := s+((1/((n:ℝ)+1):ℝ):ℂ)

theorem rightApproach_positive {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    0 < (rightApproach s n).re := by
  have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  change 0 < s.re+1/((n:ℝ)+1)
  linarith

theorem rightApproach_closed {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    rightApproach s n ∈ closedDomain := by
  have hp := rightApproach_positive hs n
  exact ⟨hp.le,by intro he; simp [he] at hp⟩

theorem rightApproach_tendsto (s : ℂ) : Tendsto (rightApproach s) atTop (𝓝 s) := by
  have ht := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def,Complex.ofReal_zero,add_zero] using
    (tendsto_const_nhds (x:=s)).add ht

theorem rightApproach_tendstoWithin {s : ℂ} (hs : 0 ≤ s.re) :
    Tendsto (rightApproach s) atTop (𝓝[closedDomain] s) :=
  tendsto_nhdsWithin_iff.mpr ⟨rightApproach_tendsto s,Eventually.of_forall (rightApproach_closed hs)⟩

/-- Actual canonical=the unchanged IN at EVERY nonzero closed parameter.
The proof compares two genuine parameter limits of the existing
open identity; no boundary identification is a premise. -/
theorem canonical_closed_eq (d : PhysicalHorizonExpansion) (hV : Integrable d.V)
    (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    canonicalHorizon d s = complexHorizonIN d.V s := by
  funext X
  have hc := (canonical_strip_analytic d X s (by linarith)).continuousAt.tendsto.comp
    (rightApproach_tendsto s)
  have hi := (in_closed_continuous hV d.continuous X s ⟨hs,hs0⟩).tendsto.comp
    (rightApproach_tendstoWithin hs)
  have he : (fun n => canonicalHorizon d (rightApproach s n) X) =
      (fun n => complexHorizonIN d.V (rightApproach s n) X) := by
    funext n
    rw [upper_kernel_canonical_eq d hV _ (rightApproach_positive hs n)]
  change Tendsto (fun n => canonicalHorizon d (rightApproach s n) X) atTop _ at hc
  rw [he] at hc
  exact tendsto_nhds_unique hc hi

theorem canonical_closed_derivative_eq (d : PhysicalHorizonExpansion) (hV : Integrable d.V)
    (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (X : ℝ) :
    deriv (canonicalHorizon d s) X = deriv (complexHorizonIN d.V s) X := by
  rw [canonical_closed_eq d hV s hs hs0]

theorem canonical_closed_state_eq (d : PhysicalHorizonExpansion) (hV : Integrable d.V)
    (s : ℂ) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (X : ℝ) :
    canonicalHorizonState d s X = (complexHorizonIN d.V s X,deriv (complexHorizonIN d.V s) X) := by
  apply Prod.ext
  · exact congrFun (canonical_closed_eq d hV s hs hs0) X
  · change continuedHorizonDerivative d.V d.w (horizonExpansionAnchor d) s X = _
    rw [←(continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv]
    exact canonical_closed_derivative_eq d hV s hs hs0 X

theorem canonical_boundary_pair_eq (d : PhysicalHorizonExpansion) (hV : Integrable d.V)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    canonicalHorizon d s = complexHorizonIN d.V s ∧
      canonicalHorizon d (-s) = complexHorizonIN d.V (-s) :=
  ⟨canonical_closed_eq d hV s hs.ge hs0,
    canonical_closed_eq d hV (-s) (by simp [hs]) (neg_ne_zero.mpr hs0)⟩

end RWZ.GreenKernel.ClosedContinuation

#print axioms RWZ.GreenKernel.ClosedContinuation.canonical_state_strip_analytic
#print axioms RWZ.GreenKernel.ClosedContinuation.rightApproach_tendsto
#print axioms RWZ.GreenKernel.ClosedContinuation.canonical_closed_eq
#print axioms RWZ.GreenKernel.ClosedContinuation.canonical_closed_state_eq
