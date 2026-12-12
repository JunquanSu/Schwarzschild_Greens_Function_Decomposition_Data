import RWZ.HorizonSplitResiduePhysical
import RWZ.ComplexHorizonStateAnalytic
import RWZ.PhysicalGreenArcs

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000

/-- Actual UP column, by reflecting the potential and the real coordinate. -/
noncomputable def horizonUpperUP (V : ℝ → ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  complexHorizonIN (GreenKernel.reflectedPotential V) s (-X)

noncomputable def horizonUpperUPprime (V : ℝ → ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  -deriv (complexHorizonIN (GreenKernel.reflectedPotential V) s) (-X)

noncomputable def horizonUpperWronskian (V : ℝ → ℝ) (s : ℂ) : ℂ :=
  complexHorizonIN V s 0*horizonUpperUPprime V s 0-
    deriv (complexHorizonIN V s) 0*horizonUpperUP V s 0

noncomputable def horizonUpperQuotient (V : ℝ → ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  complexHorizonIN V s (min X Y)*horizonUpperUP V s (max X Y)/horizonUpperWronskian V s

theorem horizon_upper_up_derivative {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X : ℝ) :
    HasDerivAt (horizonUpperUP V s) (horizonUpperUPprime V s X) X := by
  let R := GreenKernel.inSolution hs.1 (GreenKernel.reflectedPotential_integrable hVi)
    (hVc.comp continuous_neg) (by simpa only [GreenKernel.reflectedPotential_mass] using hs.2)
  have h := (R.hasDeriv_value (-X)).scomp X (hasDerivAt_id X).neg
  convert h using 1 <;> simp [R,horizonUpperUP,horizonUpperUPprime] <;> rfl

theorem horizon_upper_up_analytic {V : ℝ → ℝ} (hVi : Integrable V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X : ℝ) :
    AnalyticAt ℂ (fun t => horizonUpperUP V t X) s := by
  have hr : s ∈ complexHorizonDomain (GreenKernel.reflectedPotential V) :=
    ⟨hs.1,by simpa only [GreenKernel.reflectedPotential_mass] using hs.2⟩
  exact (complex_horizon_in_holomorphic (GreenKernel.reflectedPotential_integrable hVi) (-X)).analyticOnNhd
    (complex_horizon_domain_open _) s hr

theorem horizon_upper_upprime_analytic {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X : ℝ) :
    AnalyticAt ℂ (fun t => horizonUpperUPprime V t X) s := by
  have hr : s ∈ complexHorizonDomain (GreenKernel.reflectedPotential V) :=
    ⟨hs.1,by simpa only [GreenKernel.reflectedPotential_mass] using hs.2⟩
  exact ((complex_horizon_derivative_holomorphic (GreenKernel.reflectedPotential_integrable hVi)
    (hVc.comp continuous_neg) (-X)).analyticOnNhd (complex_horizon_domain_open _) s hr).neg

theorem horizon_upper_wronskian_analytic {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) :
    AnalyticAt ℂ (horizonUpperWronskian V) s := by
  have hH := (complex_horizon_in_holomorphic hVi 0).analyticOnNhd (complex_horizon_domain_open _) s hs
  have hJ := (complex_horizon_derivative_holomorphic hVi hVc 0).analyticOnNhd (complex_horizon_domain_open _) s hs
  exact (hH.mul (horizon_upper_upprime_analytic hVi hVc hs 0)).sub
    (hJ.mul (horizon_upper_up_analytic hVi hs 0))

theorem horizon_upper_wronskian_eq_denominator {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) :
    horizonUpperWronskian V s = GreenKernel.denominator
      (GreenKernel.inSolution hs.1 hVi hVc hs.2) (GreenKernel.upSolution hs.1 hVi hVc hs.2) := by
  have hd := (horizon_upper_up_derivative hVi hVc hs 0).deriv
  unfold GreenKernel.denominator GreenKernel.wronskianAt wronskian
  change horizonUpperWronskian V s = complexHorizonIN V s 0*deriv (horizonUpperUP V s) 0-
    horizonUpperUP V s 0*deriv (complexHorizonIN V s) 0
  rw [hd]
  unfold horizonUpperWronskian
  ring

theorem horizon_upper_wronskian_ne_zero {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) : horizonUpperWronskian V s ≠ 0 := by
  rw [horizon_upper_wronskian_eq_denominator hVi hVc hs]
  exact GreenKernel.in_up_denominator_ne_zero hs.1 hVi hVc hs.2

/-- Genuine upper full quotient analyticity follows from its actual two
holomorphic columns/state columns and the proved nonzero W, not a premise. -/
theorem horizon_upper_quotient_analytic {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ complexHorizonDomain V) (X Y : ℝ) :
    AnalyticAt ℂ (fun t => horizonUpperQuotient V t X Y) s := by
  have hH := (complex_horizon_in_holomorphic hVi (min X Y)).analyticOnNhd (complex_horizon_domain_open _) s hs
  exact (hH.mul (horizon_upper_up_analytic hVi hs (max X Y))).div
    (horizon_upper_wronskian_analytic hVi hVc hs) (horizon_upper_wronskian_ne_zero hVi hVc hs)

end RWZ
