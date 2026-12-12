import RWZ.GreenKernelClosedContinuationKernel
import RWZ.GreenKernelRealBoundaryControls
import RWZ.HorizonSplitResidueUpperControls

namespace RWZ.GreenKernel.ClosedContinuation.Controls
open Set Filter MeasureTheory
open scoped Topology

theorem genuine_approach_rows {s : ℂ} (hs : s.re = 0) (n : ℕ) :
    (rightApproach s n).re = 1/((n:ℝ)+1) ∧ (rightApproach s n).im = s.im := by
  change (s+((1/((n:ℝ)+1):ℝ):ℂ)).re = _ ∧ (s+((1/((n:ℝ)+1):ℝ):ℂ)).im = _
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,hs,zero_add,add_zero]
  trivial

theorem free_actual_state (s : ℂ) (X : ℝ) :
    complexHorizonIN (fun _=>0) s X = Complex.exp (s*(X:ℂ)) ∧
      complexHorizonFlux (fun _=>0) s X = 0 := by
  exact ⟨Volt.Controls.free_actual_IN s X,by simp [complexHorizonFlux,complexHorizonDensity]⟩

theorem free_boundary_quotient_limit :
    Tendsto (fun n => horizonUpperQuotient (fun _=>0) (rightApproach Complex.I n) 0 0)
      atTop (𝓝 (1/(-2*Complex.I))) := by
  have ht := (quotient_boundary_continuous (V:=fun _=>0) (by simp) continuous_const
    (by norm_num : Complex.I.re=0) Complex.I_ne_zero 0 0).tendsto.comp
    (rightApproach_tendstoWithin (s:=Complex.I) (by norm_num))
  rwa [horizon_upper_free_quotient_origin] at ht

theorem wrong_free_limit_sign_rejected :
    ¬ Tendsto (fun n => horizonUpperQuotient (fun _=>0) (rightApproach Complex.I n) 0 0)
      atTop (𝓝 (1/(2*Complex.I))) := by
  intro ht
  have he := tendsto_nhds_unique free_boundary_quotient_limit ht
  have hi := congrArg Complex.im he
  norm_num [Complex.div_im,Complex.normSq_apply] at hi

theorem wrong_free_limit_factor_rejected :
    ¬ Tendsto (fun n => horizonUpperQuotient (fun _=>0) (rightApproach Complex.I n) 0 0)
      atTop (𝓝 (1/(-Complex.I))) := by
  intro ht
  have he := tendsto_nhds_unique free_boundary_quotient_limit ht
  have hi := congrArg Complex.im he
  norm_num [Complex.div_im,Complex.normSq_apply] at hi

theorem RW_boundary_canonical (X : ℝ) :
    physicalRWCanonicalHorizon 6 Complex.I X = complexHorizonIN (physicalRW 6) Complex.I X ∧
      deriv (physicalRWCanonicalHorizon 6 Complex.I) X =
        deriv (complexHorizonIN (physicalRW 6) Complex.I) X := by
  exact ⟨congrFun (canonical_closed_eq (physicalRWExpansion 6) (physical_rw_integrable (by norm_num))
      Complex.I (by norm_num) Complex.I_ne_zero) X,
    canonical_closed_derivative_eq (physicalRWExpansion 6) (physical_rw_integrable (by norm_num))
      Complex.I (by norm_num) Complex.I_ne_zero X⟩

theorem Z_negative_frequency_boundary_canonical (X : ℝ) :
    physicalZerilliCanonicalHorizon 2 (by norm_num) (-2*Complex.I) X =
      complexHorizonIN (physicalZerilli 2) (-2*Complex.I) X := by
  exact congrFun (canonical_closed_eq (physicalZerilliExpansion 2 (by norm_num))
    (physical_zerilli_integrable (by norm_num)) (-2*Complex.I) (by norm_num)
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)) X

theorem wrong_RW_boundary_phase_rejected (X : ℝ) :
    physicalRWCanonicalHorizon 6 Complex.I X ≠ -complexHorizonIN (physicalRW 6) Complex.I X := by
  rw [(RW_boundary_canonical X).1]
  have hn := RealBoundary.actual_IN_ne_zero (V:=physicalRW 6) (by norm_num) Complex.I_ne_zero
    (physical_rw_integrable (by norm_num)) (physical_rw_continuous 6) X
  intro he
  apply hn
  linear_combination he/2

theorem RW_actual_kernel_boundary_limit (X Y : ℝ) :
    Tendsto (fun n => upperPhysicalKernel .axial 2 (by decide) (rightApproach Complex.I n)
        (rightApproach_positive (by norm_num : 0 ≤ Complex.I.re) n) X Y) atTop
      (𝓝 (radialKernel
        (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1)
        (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1) X Y)) :=
  physical_kernel_rightApproach .axial 2 (by decide) (by norm_num) Complex.I_ne_zero X Y

theorem signed_potential_boundary_continuity (X Y : ℝ) :
    ContinuousWithinAt (fun s => horizonUpperQuotient RealBoundary.Controls.attractive s X Y)
      closedDomain Complex.I :=
  quotient_boundary_continuous RealBoundary.Controls.attractive_integrable
    RealBoundary.Controls.attractive_continuous (by norm_num) Complex.I_ne_zero X Y

theorem zero_excluded_from_closed_domain : (0:ℂ) ∉ closedDomain := by simp [closedDomain]

end RWZ.GreenKernel.ClosedContinuation.Controls

#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.free_boundary_quotient_limit
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.wrong_free_limit_sign_rejected
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.wrong_free_limit_factor_rejected
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.RW_boundary_canonical
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.Z_negative_frequency_boundary_canonical
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.wrong_RW_boundary_phase_rejected
#print axioms RWZ.GreenKernel.ClosedContinuation.Controls.RW_actual_kernel_boundary_limit
