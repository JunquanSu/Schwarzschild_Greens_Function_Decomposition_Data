import RWZ.CompactSourceParameter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Fixed known free inverse fixture. Its two diagonal partials are each 1,
while the total derivative is 2: omitting either row or flipping its sign fails.
The expected action is independently given by the frozen spatial weak identity. -/
namespace RWZ.CompactSourceParameter.Controls
open Set Filter MeasureTheory GreenKernel
open scoped Topology ContDiff

noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def psi (x : ℝ) : ℂ := (1+(x:ℂ))*(bump x:ℂ)

theorem psi_smooth : ContDiff ℝ ∞ psi :=
  (contDiff_const.add Complex.ofRealCLM.contDiff).mul
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem psi_compact : HasCompactSupport psi :=
  (bump.hasCompactSupport.comp_left (by simp : ((0:ℝ):ℂ)=0)).mul_left

@[simp] theorem psi_zero : psi 0 = 1 := by
  have h := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simp [psi,h]

theorem psi_hasDeriv_zero : HasDerivAt psi 1 0 := by
  have he : psi =ᶠ[𝓝 (0:ℝ)] (fun x : ℝ => 1+(x:ℂ)) :=
    bump.eventuallyEq_one.mono (fun x hx => by simp [psi,hx])
  have hd := (hasDerivAt_const (0:ℝ) (1:ℂ)).add ((hasDerivAt_id (0:ℂ)).comp_ofReal)
  simpa only [zero_add] using hd.congr_of_eventuallyEq he

noncomputable def spatialSource (Y : ℝ) : ℂ := deriv (deriv psi) Y - psi Y

theorem spatialSource_smooth : ContDiff ℝ ∞ spatialSource :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp psi_smooth).2).2.sub psi_smooth

theorem spatialSource_compact : HasCompactSupport spatialSource := by
  simpa only [spatialSource,sub_eq_add_neg] using psi_compact.deriv.deriv.add psi_compact.neg'

noncomputable def fixture (P : ℝ×ℝ) : ℂ := psi P.1*spatialSource P.2

theorem fixture_C1 : ContDiff ℝ 1 fixture :=
  (contDiff_infty.mp ((psi_smooth.comp contDiff_fst).mul (spatialSource_smooth.comp contDiff_snd))) 1

theorem fixture_compact : HasCompactSupport fixture := by
  apply HasCompactSupport.of_support_subset_isCompact (psi_compact.isCompact.prod spatialSource_compact.isCompact)
  intro P hP
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hP),subset_tsupport _ (right_ne_zero_of_mul hP)⟩

noncomputable abbrev H := PhysicalCompactInverse.Controls.freeIN
noncomputable abbrev U := PhysicalCompactInverse.Controls.freeUP

theorem free_inverse (x : ℝ) : (∫ Y : ℝ, radialKernel H U x Y*spatialSource Y) = psi x := by
  have h := (RetardedInverseWeak.radial_kernel_weak continuous_const H U
    (by rw [PhysicalCompactInverse.Controls.free_W];norm_num)
    ((contDiff_infty.mp psi_smooth) 2) psi_compact x).2
  have he : (fun Y : ℝ => radialKernel H U x Y*spatialSource Y) =
      (fun Y : ℝ => radialKernel H U Y x*RetardedInverseWeak.radialTestOp (fun _ => 1) psi Y) := by
    funext Y
    rw [radialKernel_reciprocity H U x Y]
    simp only [spatialSource,RetardedInverseWeak.radialTestOp,one_mul]
  rw [he]
  simpa only [one_pow,Complex.ofReal_zero,add_zero] using h

theorem known_action (z x : ℝ) : action H U fixture (z,x) = psi z*psi x := by
  unfold action fixture
  have he : (fun Y : ℝ => radialKernel H U x Y*(psi z*spatialSource Y)) =
      (fun Y : ℝ => psi z*(radialKernel H U x Y*spatialSource Y)) := by funext Y;ring
  rw [he,integral_const_mul,free_inverse]

theorem known_observer : deriv (fun x : ℝ => action H U fixture (0,x)) 0 = 1 := by
  have he : (fun x : ℝ => action H U fixture (0,x)) = psi := by funext x;simp only [known_action,psi_zero,one_mul]
  rw [he]
  exact psi_hasDeriv_zero.deriv

theorem known_parameter : action H U (parameterSource fixture) (0,0) = 1 := by
  rw [←parameter_deriv H U fixture_C1 fixture_compact 0 0]
  have he : (fun z : ℝ => action H U fixture (z,0)) = psi := by funext z;simp only [known_action,psi_zero,mul_one]
  rw [he]
  exact psi_hasDeriv_zero.deriv

/-- Exercise the new diagonal theorem on the known two-nonzero-partials fixture. -/
theorem known_diagonal_hasDeriv : HasDerivAt (diagonal H U fixture) 2 0 := by
  simpa only [known_observer,known_parameter,one_add_one_eq_two] using
    diagonal_hasDeriv H U fixture_C1 fixture_compact 0

theorem known_diagonal_deriv : deriv (diagonal H U fixture) 0 = 2 := known_diagonal_hasDeriv.deriv

theorem omitted_parameter_rejected : deriv (diagonal H U fixture) 0 ≠ 1 := by
  rw [known_diagonal_deriv]
  norm_num

theorem wrong_parameter_sign_rejected : deriv (diagonal H U fixture) 0 ≠ 0 := by
  rw [known_diagonal_deriv]
  norm_num

theorem wrong_total_orientation_rejected : deriv (diagonal H U fixture) 0 ≠ -2 := by
  rw [known_diagonal_deriv]
  norm_num

end RWZ.CompactSourceParameter.Controls
#print axioms RWZ.CompactSourceParameter.Controls.known_diagonal_hasDeriv
