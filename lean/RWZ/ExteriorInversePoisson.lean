import RWZ.ExteriorInverseMajorant
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ
open Real Complex Set Metric Filter MeasureTheory
open scoped Topology

theorem exterior_circle_mean {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hi : IntervalIntegrable (fun θ => f (circleMap 0 r θ)) volume 0 (2*Real.pi)) :
    (∫ θ in (0:ℝ)..2*Real.pi, f (circleMap 0 r θ)) = (2*Real.pi:ℂ)*f 0 := by
  have hc := hf.circleIntegral_sub_inv_smul (show (0:ℂ) ∈ ball 0 r by simpa using hr)
  rw [circleIntegral] at hc
  have he : (fun θ : ℝ => deriv (circleMap (0:ℂ) r) θ •
      ((circleMap 0 r θ-0)⁻¹ • f (circleMap 0 r θ))) =
      fun θ => Complex.I*f (circleMap 0 r θ) := by
    ext θ
    have hn : circleMap 0 r θ ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_circleMap_zero,abs_of_pos hr]
      exact hr.ne'
    rw [deriv_circleMap,smul_eq_mul,smul_eq_mul,sub_zero]
    field_simp
    ring
  rw [he,intervalIntegral.integral_const_mul] at hc
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [smul_eq_mul,mul_assoc,mul_left_comm] using hc

theorem exterior_disk_one_add_ne_zero {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) : 1+z ≠ 0 := by
  intro he
  have hz' : z = -1 := by linear_combination he
  rw [hz'] at hz
  norm_num at hz
  linarith

theorem exterior_poisson_real_identity (z : ℂ) (hz : 1+z ≠ 0) :
    ((1-z)/(1+z)).re*‖1+z‖^2 = 1-‖z‖^2 := by
  have hd : Complex.normSq (1+z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.div_re]
  field_simp
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.sub_im,Complex.add_im,
    Complex.one_im,zero_sub,zero_add,Complex.normSq_apply]
  ring

/-- Exact one-period integral, derived from the actual Cauchy formula.
It is used ONLY for an explicit majorant, never to periodically reset the
nonperiodic physical exterior inverse. -/
theorem exterior_poisson_period {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ θ in (0:ℝ)..2*Real.pi, (‖1+circleMap 0 r θ‖^2)⁻¹) = 2*Real.pi/(1-r^2) := by
  let f : ℂ → ℂ := fun z => (1-z)/(1+z)
  have hden (z : ℂ) (hz : z ∈ closedBall 0 r) : 1+z ≠ 0 :=
    exterior_disk_one_add_ne_zero hr1 (by simpa using hz)
  have hf : DifferentiableOn ℂ f (closedBall 0 r) := by
    intro z hz
    exact (((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div
      ((differentiableAt_const (1:ℂ)).add differentiableAt_id) (hden z hz)).differentiableWithinAt
  have hcz (θ : ℝ) : circleMap 0 r θ ∈ closedBall (0:ℂ) r := by
    simp only [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_pos hr,le_refl]
  have hcont : Continuous (fun θ => f (circleMap 0 r θ)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro θ
    exact hden _ (hcz θ)
  have hi := hcont.intervalIntegrable (μ := volume) (0:ℝ) (2*Real.pi)
  have hmean := exterior_circle_mean hr f hf hi
  have hre := Complex.reCLM.intervalIntegral_comp_comm hi
  rw [hmean] at hre
  have hrealmean : (∫ θ in (0:ℝ)..2*Real.pi, (f (circleMap 0 r θ)).re) = 2*Real.pi := by
    simpa [f] using hre
  have he : (fun θ : ℝ => (f (circleMap 0 r θ)).re) =
      fun θ => (1-r^2)*(‖1+circleMap 0 r θ‖^2)⁻¹ := by
    ext θ
    have hh := exterior_poisson_real_identity (circleMap 0 r θ) (hden _ (hcz θ))
    rw [norm_circleMap_zero,abs_of_pos hr] at hh
    have hn : ‖1+circleMap 0 r θ‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden _ (hcz θ)))
    change ((1-circleMap 0 r θ)/(1+circleMap 0 r θ)).re = _
    apply (eq_div_iff hn).mpr
    exact hh
  rw [he,intervalIntegral.integral_const_mul] at hrealmean
  have hn : 1-r^2 ≠ 0 := by nlinarith
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using hrealmean

end RWZ

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior inverse: actual rational Q and the period majorant", "Title"], Cell["Sources: actual complex RW/Z potentials in RWZ/LambertPhysical.lean; exact quadratic identity in RWZ/LambertQuadratic.lean; Cauchy integral formula in pinned mathlib Analysis/Complex/CauchyIntegral.lean. Periodicity is applied to this explicit scalar majorant only, never to the physical exterior inverse. Assumptions 0<r<1, real h,t,x,y and z!=0 where the displayed integral is divided by z^2. Wrong Poisson denominator sign is rejected at r=1/2.", "Text"], Cell[BoxData["ClearAll[r,t,x,y,h,z,L,lam]; j=Integrate[1/(1+2r Cos[t]+r^2),{t,0,2Pi},Assumptions->0<r<1];qR=(z-1)(L z-3)/z^4;qZ=(z-1)(8lam^2(lam+1)z^3+12lam^2 z^2+18lam z+9)/(z^4(2lam z+3)^2);\nchecks={FullSimplify[j-2Pi/(1-r^2),Assumptions->0<r<1]==0,FullSimplify[(j-2Pi/(1+r^2))/.r->1/2]==16Pi/15,FullSimplify[ComplexExpand[Re[(1-(x+I y))/(1+(x+I y))]]*((1+x)^2+y^2)-(1-x^2-y^2)]==0,FullSimplify[ComplexExpand[Abs[1+Exp[h+I t]]^2-Exp[2h]Abs[1+Exp[-h+I t]]^2]]==0,Together[qR-((z-1)(L z-3))/z^4]==0,Together[qZ-((z-1)(8lam^2(lam+1)z^3+12lam^2 z^2+18lam z+9)/(2lam z+3)^2)/z^4]==0,FullSimplify[Integrate[s Exp[s z],{s,0,1}]*z^2-(1+(z-1)Exp[z]),Assumptions->z!=0]==0};If[!And@@checks,Print[checks];Exit[2]];<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"periodIntegral\"->j|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "7"}], ",", RowBox[{"\"passed\"", "", "7"}], ",", RowBox[{"\"periodIntegral\"", "", RowBox[{"-", FractionBox[RowBox[{"2", " ", "π"}], RowBox[{RowBox[{"-", "1"}], "+", SuperscriptBox["r", "2"]}]]}]}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
