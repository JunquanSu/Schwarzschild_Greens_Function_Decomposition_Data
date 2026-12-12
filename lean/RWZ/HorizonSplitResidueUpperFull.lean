import RWZ.HorizonSplitResidueUpperAnalytic

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem horizon_upper_quotient_eq_radialKernel {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X Y : ℝ) :
    horizonUpperQuotient V s X Y = GreenKernel.radialKernel
      (GreenKernel.inSolution hs.1 hVi hVc hs.2) (GreenKernel.upSolution hs.1 hVi hVc hs.2) X Y := by
  unfold horizonUpperQuotient
  rw [horizon_upper_wronskian_eq_denominator hVi hVc hs]
  rfl

theorem horizon_upper_unit_jost_eq_quotient {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X Y : ℝ) :
    upperUnitJostGreen hVi hVc (Complex.I*s) X Y = horizonUpperQuotient V s X Y := by
  have hk : 0 < (Complex.I*s).im ∧ potentialMass V < ‖Complex.I*s‖ := by
    simpa [Complex.mul_im,norm_mul] using hs
  have he : -Complex.I*(Complex.I*s) = s := by
    rw [←mul_assoc,show -Complex.I*Complex.I=(1:ℂ) by simp,one_mul]
  unfold upperUnitJostGreen
  rw [dif_pos hk]
  simp only [he]
  exact (horizon_upper_quotient_eq_radialKernel hVi hVc hs X Y).symm

/-- Analyticity of the ACTUAL zero-totalized upper Jost kernel on its open
physical domain. The zero extension is irrelevant to this genuine UHP germ. -/
theorem horizon_upper_unit_jost_analytic {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X Y : ℝ) :
    AnalyticAt ℂ (fun t => upperUnitJostGreen hVi hVc (Complex.I*t) X Y) s := by
  have he : (fun t => upperUnitJostGreen hVi hVc (Complex.I*t) X Y) =ᶠ[𝓝 s]
      (fun t => horizonUpperQuotient V t X Y) := by
    filter_upwards [(complex_horizon_domain_open V).mem_nhds hs] with t ht
    exact horizon_upper_unit_jost_eq_quotient hVi hVc ht X Y
  exact (horizon_upper_quotient_analytic hVi hVc hs X Y).congr he.symm

theorem horizon_upper_unit_jost_k_analytic {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X Y : ℝ) :
    AnalyticAt ℂ (fun k => upperUnitJostGreen hVi hVc k X Y) (Complex.I*s) := by
  have hi : -Complex.I*(Complex.I*s) = s := by
    rw [←mul_assoc,show -Complex.I*Complex.I=(1:ℂ) by simp,one_mul]
  have ha := horizon_upper_unit_jost_analytic hVi hVc hs X Y
  rw [←hi] at ha
  have hl : AnalyticAt ℂ (fun k : ℂ => -Complex.I*k) (Complex.I*s) := by fun_prop
  convert ha.comp hl using 1
  funext k
  simp only [Function.comp_apply]
  rw [←mul_assoc,show Complex.I*(-Complex.I)=(1:ℂ) by simp,one_mul]

end RWZ
