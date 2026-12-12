import RWZ.PhysicalCompactInverse
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Compact C² weak source of the actual radial Green kernel, by spatial
Lagrange/FTC integration by parts. No time-source claim is an input. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory GreenKernel PhysicalCompactInverse
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def radialTestOp (A : ℝ → ℂ) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  deriv (deriv f) X - A X * f X

noncomputable def lagrangeTest (H : ClassicalSolution A) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  H.value X * deriv f X - deriv H.value X * f X

theorem test_first (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

theorem radialTestOp_continuous (hA : Continuous A) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (radialTestOp A f) :=
  ((test_first f hf).continuous_deriv (by norm_num)).sub (hA.mul hf.continuous)

theorem radialTestOp_compact {f : ℝ → ℂ} (hfc : HasCompactSupport f) :
    HasCompactSupport (radialTestOp A f) :=
  by
  have hc : HasCompactSupport (fun X => A X * f X) := hfc.mul_left
  have hn : HasCompactSupport (fun X => -(A X * f X)) := hc.neg'
  simpa only [radialTestOp,sub_eq_add_neg] using hfc.deriv.deriv.add hn

theorem lagrangeTest_hasDeriv (H : ClassicalSolution A) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (X : ℝ) :
    HasDerivAt (lagrangeTest H f) (H.value X * radialTestOp A f X) X := by
  have hd := ((H.hasDeriv_value X).mul
    (((test_first f hf).differentiable (by norm_num) X).hasDerivAt)).sub
    ((H.hasDeriv_first X).mul ((hf.differentiable (by norm_num) X).hasDerivAt))
  apply hd.congr_deriv
  dsimp [radialTestOp]
  ring

/-- A single compact test supplies cutoffs clearing f, f' and its operator. -/
theorem test_cutoff {f : ℝ → ℂ} (hfc : HasCompactSupport f) (Y : ℝ) :
    ∃ a b : ℝ, a < Y ∧ Y < b ∧ f a = 0 ∧ deriv f a = 0 ∧
      f b = 0 ∧ deriv f b = 0 ∧ Function.support (radialTestOp A f) ⊆ Ioc a b := by
  let K := tsupport f ∪ tsupport (deriv f) ∪ tsupport (radialTestOp A f)
  have hK : IsCompact K := (hfc.isCompact.union hfc.deriv.isCompact).union
    (radialTestOp_compact hfc).isCompact
  obtain ⟨l, hl⟩ := hK.bddBelow
  obtain ⟨u, hu⟩ := hK.bddAbove
  let a := min l Y - 1
  let b := max u Y + 1
  have hal : a < l := by dsimp [a];have := min_le_left l Y;linarith
  have hub : u < b := by dsimp [b];have := le_max_left u Y;linarith
  have haK : a ∉ K := fun h => (not_le.mpr hal) (hl h)
  have hbK : b ∉ K := fun h => (not_le.mpr hub) (hu h)
  refine ⟨a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [a];have := min_le_right l Y;linarith
  · dsimp [b];have := le_max_right u Y;linarith
  · exact Function.nmem_support.mp (fun h => haK (Or.inl (Or.inl (subset_tsupport f h))))
  · exact Function.nmem_support.mp (fun h => haK (Or.inl (Or.inr (subset_tsupport (deriv f) h))))
  · exact Function.nmem_support.mp (fun h => hbK (Or.inl (Or.inl (subset_tsupport f h))))
  · exact Function.nmem_support.mp (fun h => hbK (Or.inl (Or.inr (subset_tsupport (deriv f) h))))
  · intro X hX
    have hk : X ∈ K := Or.inr (subset_tsupport (radialTestOp A f) hX)
    exact ⟨hal.trans_le (hl hk),(hu hk).trans hub.le⟩

/-- Exact weak source for any classical source-normalized two-solution kernel. -/
theorem radial_kernel_weak (hA : Continuous A) (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (Y : ℝ) :
    Integrable (fun X => radialKernel H U X Y * radialTestOp A f X) ∧
      (∫ X, radialKernel H U X Y * radialTestOp A f X) = f Y := by
  have hop := radialTestOp_continuous hA hf
  have hopc : HasCompactSupport (radialTestOp A f) := radialTestOp_compact hfc
  have hi := PhysicalCompactInverse.integrable H U hop hopc Y
  have he : (fun X => radialKernel H U X Y * radialTestOp A f X) =
      (fun X => radialKernel H U Y X * radialTestOp A f X) :=
    funext (fun X => by rw [radialKernel_reciprocity H U X Y])
  refine ⟨he.symm ▸ hi,?_⟩
  rw [he]
  obtain ⟨a,b,ha,hb,hfa,hfpa,hfb,hfpb,hsupp⟩ := test_cutoff (A := A) hfc Y
  change PhysicalCompactInverse.action H U (radialTestOp A f) Y = _
  rw [PhysicalCompactInverse.eq_finite H U hsupp,
    finiteKernelIntegral_eq_action H U hop ha.le hb.le]
  have hL : (∫ X in a..Y, H.value X * radialTestOp A f X) =
      lagrangeTest H f Y - lagrangeTest H f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => lagrangeTest_hasDeriv H hf X)
      ((H.regularity.continuous.mul hop).intervalIntegrable a Y)
  have hR : (∫ X in Y..b, U.value X * radialTestOp A f X) =
      lagrangeTest U f b - lagrangeTest U f Y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => lagrangeTest_hasDeriv U hf X)
      ((U.regularity.continuous.mul hop).intervalIntegrable Y b)
  unfold finiteAction
  rw [hL,hR]
  have hzH : lagrangeTest H f a = 0 := by simp [lagrangeTest,hfa,hfpa]
  have hzU : lagrangeTest U f b = 0 := by simp [lagrangeTest,hfb,hfpb]
  rw [hzH,hzU]
  calc
    _ = wronskianAt H U Y / denominator H U * f Y := by
      dsimp [lagrangeTest,wronskianAt,RWZ.wronskian]
      ring
    _ = f Y := by rw [wronskianAt_eq_denominator,div_self hW,one_mul]

/-- ACTUAL all-Re(s)>0 final type: only physical parameters and C_c² test conditions. -/
theorem actual_frequency_weak (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (Y : ℝ) :
    Integrable (fun X => upperPhysicalKernel p ell hell s hs X Y *
      (deriv (deriv f) X - (s^2 + (physicalPotential p ell X : ℂ)) * f X)) ∧
    (∫ X, upperPhysicalKernel p ell hell s hs X Y *
      (deriv (deriv f) X - (s^2 + (physicalPotential p ell X : ℂ)) * f X)) = f Y :=
  radial_kernel_weak (by have := (physical_potential_properties p ell hell).1; fun_prop)
    (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)
    (Volt.physical_all_UHP_W_nonzero p ell hell hs) hf hfc Y

end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.actual_frequency_weak
