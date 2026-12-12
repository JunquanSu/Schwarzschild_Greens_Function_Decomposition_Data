import RWZ.RetardedInverseWeak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Fixed nonzero C-infinity compact controls. These are validation fixtures,
not premises of the physical wrappers. The spacetime fixture includes a
mixed T*X factor; the main theorem quantifies over arbitrary compact smooth tests. -/
namespace RWZ.RetardedInverseWeak.Controls
open Set MeasureTheory GreenKernel PhysicalCompactInverse
open scoped ContDiff

noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def spatialTest (X : ℝ) : ℂ := (bump X:ℂ)

theorem spatial_smooth : ContDiff ℝ ∞ spatialTest :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

theorem spatial_compact : HasCompactSupport spatialTest :=
  bump.hasCompactSupport.comp_left (by simp)

@[simp] theorem spatial_zero : spatialTest 0 = 1 := by
  have h := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simp only [spatialTest,h,Complex.ofReal_one]

noncomputable def spacetimeTest (P : ℝ×ℝ) : ℂ :=
  spatialTest P.1*spatialTest P.2*(1+(P.1:ℂ)*(P.2:ℂ))

theorem spacetime_smooth : ContDiff ℝ ∞ spacetimeTest := by
  unfold spacetimeTest
  exact ((spatial_smooth.comp contDiff_fst).mul (spatial_smooth.comp contDiff_snd)).mul
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)))

theorem spacetime_compact : HasCompactSupport spacetimeTest := by
  apply HasCompactSupport.of_support_subset_isCompact
    (spatial_compact.isCompact.prod spatial_compact.isCompact)
  intro P hP
  have hprod : spatialTest P.1*spatialTest P.2 ≠ 0 := left_ne_zero_of_mul hP
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hprod),
    subset_tsupport _ (right_ne_zero_of_mul hprod)⟩

@[simp] theorem spacetime_zero : spacetimeTest (0,0) = 1 := by simp [spacetimeTest]

/-- Known free spatial +source, through precisely the generic weak-kernel
entry point used by the actual wrapper. -/
theorem free_frequency_source :
    (∫ X : ℝ, radialKernel PhysicalCompactInverse.Controls.freeIN
      PhysicalCompactInverse.Controls.freeUP X 0 *
        radialTestOp (fun _ => 1) spatialTest X) = 1 := by
  simpa using (radial_kernel_weak continuous_const
    PhysicalCompactInverse.Controls.freeIN PhysicalCompactInverse.Controls.freeUP
    (by rw [PhysicalCompactInverse.Controls.free_W];norm_num)
    ((contDiff_infty.mp spatial_smooth) 2) spatial_compact 0).2

theorem free_wrong_sign_rejected :
    (∫ X : ℝ, radialKernel PhysicalCompactInverse.Controls.freeIN
      PhysicalCompactInverse.Controls.freeUP X 0 *
        radialTestOp (fun _ => 1) spatialTest X) ≠ -1 := by
  rw [free_frequency_source]
  norm_num

theorem free_omitted_jump_rejected :
    (∫ X : ℝ, radialKernel PhysicalCompactInverse.Controls.freeIN
      PhysicalCompactInverse.Controls.freeUP X 0 *
        radialTestOp (fun _ => 1) spatialTest X) ≠ 0 := by
  rw [free_frequency_source]
  exact one_ne_zero

/-- Both actual parities, ell=2, s=1; this is beyond the old Born mass domain. -/
theorem actual_frequency_source (p : Parity) :
    (∫ X : ℝ, upperPhysicalKernel p 2 (by decide) 1 (by norm_num) X 0 *
      radialTestOp (fun x => 1+(physicalPotential p 2 x:ℂ)) spatialTest X) = 1 := by
  simpa only [radialTestOp,one_pow,spatial_zero] using
    (actual_frequency_weak p 2 (by decide) 1 (by norm_num)
      ((contDiff_infty.mp spatial_smooth) 2) spatial_compact 0).2

noncomputable def timePair (p : Parity) : ℂ :=
  ∫ P : ℝ×ℝ, weakTimeKernel p 2 (by decide) 1 (by norm_num) P.2 0 P.1 *
    waveTest (fun X => (physicalPotential p 2 X:ℂ)) spacetimeTest P

/-- Actual RW and Zerilli time source is NEGATIVE, on a fixed nonzero test. -/
theorem actual_time_source (p : Parity) : timePair p = -1 := by
  simpa only [timePair,spacetime_zero] using
    (actual_time_weak_source p 2 (by decide) 1 (by norm_num) 0
      spacetime_smooth spacetime_compact).2

theorem actual_wrong_time_sign_rejected (p : Parity) : timePair p ≠ 1 := by
  rw [actual_time_source]
  norm_num

theorem actual_omitted_time_source_rejected (p : Parity) : timePair p ≠ 0 := by
  rw [actual_time_source]
  norm_num

/-- Dropping 1/(2pi) multiplies the source by 2pi; the native control rejects it. -/
theorem actual_missing_normalization_rejected (p : Parity) :
    (2*Real.pi:ℂ)*timePair p ≠ -1 := by
  rw [actual_time_source]
  intro h
  have hr := congrArg Complex.re h
  simp only [mul_neg,mul_one,Complex.neg_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
    mul_zero,sub_zero] at hr
  norm_num at hr
  have hp := Real.two_le_pi
  linarith

end RWZ.RetardedInverseWeak.Controls
#print axioms RWZ.RetardedInverseWeak.Controls.actual_time_source
