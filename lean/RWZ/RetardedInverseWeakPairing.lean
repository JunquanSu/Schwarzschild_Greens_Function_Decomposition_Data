import RWZ.RetardedInverseWeakFubini
import RWZ.RetardedInverseWeakSpectral
import RWZ.RetardedInverseWeakFree

/-! Actual full time-kernel compact-test pairing, retaining the explicit
free step and the ordinary L1 residual IFT. No causality assumption. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel RetardedInverse
open scoped Topology ContDiff

theorem free_kernel_joint_continuous (c : ℝ) (hc : 0<c) (Y : ℝ) :
    Continuous (fun P : ℝ×ℝ => freeKernel (Complex.I*lineS c P.1) P.2 Y) := by
  have he : (fun P : ℝ×ℝ => freeKernel (Complex.I*lineS c P.1) P.2 Y) =
      (fun P : ℝ×ℝ => -Complex.exp (-lineS c P.1*((|P.2-Y|:ℝ):ℂ))/(2*lineS c P.1)) :=
    funext (fun P => freeKernel_line c P.1 P.2 Y)
  rw [he]
  apply Continuous.div
  · unfold lineS
    fun_prop
  · unfold lineS
    fun_prop
  · intro P
    exact mul_ne_zero (by norm_num) (lineS_nonzero hc P.1)

theorem actual_kernel_joint_measurable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) :
    Measurable (fun P : ℝ×ℝ => lineKernel p ell hell c hc P.1 P.2 Y) := by
  have he : (fun P : ℝ×ℝ => lineKernel p ell hell c hc P.1 P.2 Y) =
      (fun P : ℝ×ℝ => lineRemainder p ell hell c hc P.2 Y P.1 +
        freeKernel (Complex.I*lineS c P.1) P.2 Y) := by funext P;unfold lineRemainder;ring
  rw [he]
  exact (line_remainder_joint_measurable p ell hell c hc Y).add
    (free_kernel_joint_continuous c hc Y).measurable

theorem actual_kernel_test_spectral_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) (q : ℝ → ℂ) (hq : Continuous q)
    {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => lineKernel p ell hell c hc P.1 P.2 Y*q P.2*
      laplaceTest φ (lineS c P.1) P.2) (volume.prod volume) := by
  obtain ⟨D,hD,hb⟩ := actual_kernel_global_bound p ell hell c hc
  have hi := bounded_test_spectral_integrable (fun ξ X => lineKernel p ell hell c hc ξ X Y)
    (actual_kernel_joint_measurable p ell hell c hc Y) D hD.le (fun ξ X => hb ξ X Y) q hq
    (laplaceWeighted_smooth hφ (c:ℂ)) (laplaceWeighted_compact hφc (c:ℂ))
  simpa only [←laplaceTest_as_angular] using hi

theorem free_kernel_test_spectral_integrable (c : ℝ) (hc : 0<c) (Y : ℝ)
    (q : ℝ → ℂ) (hq : Continuous q) {φ : ℝ×ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => freeKernel (Complex.I*lineS c P.1) P.2 Y*q P.2*
      laplaceTest φ (lineS c P.1) P.2) (volume.prod volume) := by
  have hi := bounded_test_spectral_integrable (fun ξ X => freeKernel (Complex.I*lineS c ξ) X Y)
    (free_kernel_joint_continuous c hc Y).measurable (1/(2*c)) (by positivity)
    (fun ξ X => free_line_uniform c hc ξ X Y) q hq
    (laplaceWeighted_smooth hφ (c:ℂ)) (laplaceWeighted_compact hφc (c:ℂ))
  simpa only [←laplaceTest_as_angular] using hi

theorem free_time_joint_measurable (Y : ℝ) :
    Measurable (fun P : ℝ×ℝ => freeTime |P.2-Y| P.1) := by
  have hs : MeasurableSet {P : ℝ×ℝ | |P.2-Y|<P.1} :=
    (isOpen_lt (by fun_prop) continuous_fst).measurableSet
  exact measurable_const.ite hs measurable_const

theorem free_time_norm (d T : ℝ) : ‖freeTime d T‖≤(1/2:ℝ) := by
  unfold freeTime
  split_ifs <;> norm_num

theorem free_time_test_integrable (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => freeTime |P.2-Y| P.1*φ P) := by
  have hi : Integrable (fun P : ℝ×ℝ => (1/2:ℝ)*‖φ P‖) :=
    (hφ.integrable_of_hasCompactSupport hφc).norm.const_mul _
  apply hi.mono' ((free_time_joint_measurable Y).mul hφ.measurable).aestronglyMeasurable
  exact Eventually.of_forall (fun P => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (free_time_norm _ _) (norm_nonneg _))

/-- Free retarded-step pairing for general compact smooth spacetime tests,
including an arbitrary continuous spatial multiplier. -/
theorem free_spacetime_pairing (c : ℝ) (hc : 0<c) (Y : ℝ) (q : ℝ → ℂ) (hq : Continuous q)
    {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ P : ℝ×ℝ, freeTime |P.2-Y| P.1*(q P.2*φ P)) =
      (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, ∫ X : ℝ,
        freeKernel (Complex.I*lineS c ξ) X Y*q X*laplaceTest φ (lineS c ξ) X) := by
  have hqφ : Continuous (fun P : ℝ×ℝ => q P.2*φ P) := (hq.comp continuous_snd).mul hφ.continuous
  have hqφc : HasCompactSupport (fun P : ℝ×ℝ => q P.2*φ P) := hφc.mul_left
  have hi := free_time_test_integrable Y hqφ hqφc
  have hi' : Integrable (fun P : ℝ×ℝ => freeTime |P.2-Y| P.1*(q P.2*φ P))
      (volume.prod volume) := by simpa only [Measure.volume_eq_prod] using hi
  have hs := free_kernel_test_spectral_integrable c hc Y q hq hφ hφc
  have hp (X : ℝ) : (∫ T : ℝ, freeTime |X-Y| T*φ (T,X)) =
      (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, freeKernel (Complex.I*lineS c ξ) X Y*laplaceTest φ (lineS c ξ) X) := by
    have hf : ContDiff ℝ 2 (fun T : ℝ => φ (T,X)) :=
      (contDiff_infty.mp (hφ.comp (contDiff_id.prodMk contDiff_const))) 2
    rw [free_time_pairing c hc |X-Y| hf (compact_slice φ hφc X)]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [freeKernel_line,laplaceTest_as_angular]
    rfl
  calc
    _ = ∫ X : ℝ, ∫ T : ℝ, freeTime |X-Y| T*(q X*φ (T,X)) := by
      rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_symm _ hi']
    _ = ∫ X : ℝ, q X*(∫ T : ℝ, freeTime |X-Y| T*φ (T,X)) := by
      apply integral_congr_ae
      filter_upwards [] with X
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun T => by ring)
    _ = ∫ X : ℝ, q X*((1/(2*Real.pi:ℂ))*(∫ ξ : ℝ,
        freeKernel (Complex.I*lineS c ξ) X Y*laplaceTest φ (lineS c ξ) X)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun X => congrArg (fun z : ℂ => q X*z) (hp X))
    _ = (1/(2*Real.pi:ℂ))*(∫ X : ℝ, ∫ ξ : ℝ,
        freeKernel (Complex.I*lineS c ξ) X Y*q X*laplaceTest φ (lineS c ξ) X) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with X
      rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun ξ => by ring)
    _ = _ := congrArg (fun z : ℂ => (1/(2*Real.pi:ℂ))*z)
      (integral_integral_swap (f := fun ξ X =>
        freeKernel (Complex.I*lineS c ξ) X Y*q X*laplaceTest φ (lineS c ξ) X) hs).symm

/-- The actual time representative specified by MAIN Phase1. Its front
value is merely a total-function convention, never an equality-front claim. -/
noncomputable def weakTimeKernel (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (X Y T : ℝ) : ℂ :=
  freeTime |X-Y| T + remainderIFT p ell hell c hc X Y T

/-- Ordinary spacetime pairing exists for every continuous compact test. -/
theorem actual_time_test_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) {φ : ℝ×ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => weakTimeKernel p ell hell c hc P.2 Y P.1*φ P) := by
  simpa only [weakTimeKernel,add_mul] using
    (free_time_test_integrable Y hφ hφc).add
      (actual_remainder_pairing_integrable p ell hell c hc Y hφ hφc)

/-- Full actual time representative = the full actual spectral pairing.
The physical kernel is never assumed to be an inverse or a causal family. -/
theorem actual_time_pairing (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0<c) (Y : ℝ) (q : ℝ → ℂ) (hq : Continuous q)
    {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ P : ℝ×ℝ, weakTimeKernel p ell hell c hc P.2 Y P.1*(q P.2*φ P)) =
      (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, ∫ X : ℝ,
        lineKernel p ell hell c hc ξ X Y*q X*laplaceTest φ (lineS c ξ) X) := by
  have hqφ : Continuous (fun P : ℝ×ℝ => q P.2*φ P) := (hq.comp continuous_snd).mul hφ.continuous
  have hqφc : HasCompactSupport (fun P : ℝ×ℝ => q P.2*φ P) := hφc.mul_left
  have ht0 := free_time_test_integrable Y hqφ hqφc
  have htR := actual_remainder_pairing_integrable p ell hell c hc Y hqφ hqφc
  have hp0 := free_spacetime_pairing c hc Y q hq hφ hφc
  have hpR : (∫ P : ℝ×ℝ, remainderIFT p ell hell c hc P.2 Y P.1*(q P.2*φ P)) =
      (1/(2*Real.pi:ℂ))*(∫ ξ : ℝ, ∫ X : ℝ,
        lineRemainder p ell hell c hc X Y ξ*q X*laplaceTest φ (lineS c ξ) X) := by
    rw [actual_remainder_pairing_laplace p ell hell c hc Y hqφ hqφc]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ξ
    apply integral_congr_ae
    filter_upwards [] with X
    rw [laplaceTest_spatial_mul]
    ring
  have hs := actual_kernel_test_spectral_integrable p ell hell c hc Y q hq hφ hφc
  have hs0 := free_kernel_test_spectral_integrable c hc Y q hq hφ hφc
  have hsplit : (∫ ξ : ℝ, ∫ X : ℝ,
      lineRemainder p ell hell c hc X Y ξ*q X*laplaceTest φ (lineS c ξ) X) =
      (∫ ξ : ℝ, ∫ X : ℝ, lineKernel p ell hell c hc ξ X Y*q X*laplaceTest φ (lineS c ξ) X) -
      (∫ ξ : ℝ, ∫ X : ℝ, freeKernel (Complex.I*lineS c ξ) X Y*q X*laplaceTest φ (lineS c ξ) X) := by
    simpa only [lineRemainder,sub_mul,Prod.fst,Prod.snd] using integral_integral_sub hs hs0
  calc
    _ = (∫ P : ℝ×ℝ, freeTime |P.2-Y| P.1*(q P.2*φ P)) +
        (∫ P : ℝ×ℝ, remainderIFT p ell hell c hc P.2 Y P.1*(q P.2*φ P)) := by
      simp_rw [weakTimeKernel,add_mul]
      exact integral_add ht0 htR
    _ = _ := by rw [hp0,hpR,hsplit];ring


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.free_spacetime_pairing
#print axioms RWZ.RetardedInverseWeak.actual_kernel_test_spectral_integrable
