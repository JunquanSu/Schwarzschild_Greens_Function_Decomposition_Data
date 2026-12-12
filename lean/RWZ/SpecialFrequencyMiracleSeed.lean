import RWZ.SpecialFrequencyLaurent
import RWZ.PhysicalFrobeniusOperator
import RWZ.PhysicalFrobeniusSource

/-! Actual analytic unit AS seed; no continued-IN or obstruction premise.

Self-contained Mathematica Notebook expression retained under the write scope:
Notebook[{
 Cell["Actual RW unit AS seed: rational Euler equation", "Title"],
 Cell["rho=r/(2M), L>=6, gamma=L(L-2)/6, z=(1-rho)Exp[rho]. The actual inverse on the physical disk has theta rho=(rho-1)/rho. This verifies the rational identity only, not a finite continued IN selection.", "Text"],
 Cell["The rational seed is a=(L-2+3/rho)/(L+1). theta a=-3(rho-1)/((L+1)rho^3), theta^2 a=3(rho-1)(2rho-3)/((L+1)rho^5). Source: actual physicalComplexRho inverse derivative and the AS seed in AlgebraicallySpecialSeed.lean. The changed-drift control at L6,rho5/4 must be nonzero.", "Text"],
 Cell[BoxData["ClearAll[rho,L,gamma,a,theta,q,check,wrong]; $Assumptions=L>=6&&rho>0; gamma=L(L-2)/6; a=(L-2+3/rho)/(L+1); theta[f_]:=(rho-1)/rho D[f,rho]; q=(rho-1)(L rho-3)/rho^4; check=FullSimplify[theta[theta[a]]-2gamma theta[a]-q a]; wrong=FullSimplify[(theta[theta[a]]+2gamma theta[a]-q a)/.{L->6,rho->5/4}]; If[check=!=0||wrong=!=-768/875,Abort[]]; {check,Block[{$Assumptions=L>=6},Limit[a,rho->1]],wrong}"], "Input"],
 Cell[BoxData["{0,1,-768/875}"], "Output"]
}]
The embedded Notebook expression is a reproducible symbolic companion;
kernel-checked proofs below provide the admission evidence in this task.
The initial CAS evaluation returned identity 0, unit 1 and wrong-drift
residual -768/875 at L6,rho5/4 (0.823s). It also emitted Limit::alimv for
the irrelevant global rho assumption; the retained cell scopes that limit's
assumptions explicitly. No numerical fit or continued-IN value is involved.
-/
namespace RWZ
open Complex Set Filter
open scoped Topology

noncomputable def miracleSeed (L : ℝ) (z : ℂ) : ℂ :=
  ((L:ℂ)-2+3/physicalComplexRho z)/((L:ℂ)+1)

noncomputable def miracleTheta (f : ℂ → ℂ) (z : ℂ) : ℂ := z*deriv f z

theorem miracle_seed_unit {L : ℝ} (hL : 6 ≤ L) : miracleSeed L 0 = 1 := by
  have hden : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by linarith)
  simp [miracleSeed,physicalComplexRho,physical_lambert_zero]
  field_simp [hden]
  <;> ring

theorem miracle_seed_analytic {L : ℝ} (hL : 6 ≤ L) :
    AnalyticOnNhd ℂ (miracleSeed L) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hr := physical_complex_rho_analytic z hz
  have hn := physical_complex_rho_ne_zero z (by simpa using hz)
  unfold miracleSeed
  simpa only [div_eq_mul_inv] using
    (analyticAt_const.add (analyticAt_const.div hr hn)).mul
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ((L:ℂ)+1)⁻¹) z)

theorem miracle_rho_derivative {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt physicalComplexRho
      (-(Complex.exp (physicalComplexRho z)*physicalComplexRho z)⁻¹) z := by
  simpa only [physicalComplexRho] using (physical_lambert_derivative z hz).const_sub 1

theorem miracle_rho_theta {z : ℂ} (hz : ‖z‖ < 1) :
    z*deriv physicalComplexRho z = (physicalComplexRho z-1)/physicalComplexRho z := by
  rw [(miracle_rho_derivative hz).deriv]
  have hn := physical_complex_rho_ne_zero z hz
  have hi := physical_complex_rho_inverse z hz
  nth_rw 1 [←hi]
  field_simp [hn,Complex.exp_ne_zero]
  <;> ring

theorem miracle_seed_theta {L : ℝ} (hL : 6 ≤ L) {z : ℂ} (hz : ‖z‖ < 1) :
    miracleTheta (miracleSeed L) z =
      -3*(physicalComplexRho z-1)/(((L:ℂ)+1)*physicalComplexRho z^3) := by
  have hn := physical_complex_rho_ne_zero z hz
  have hden : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by linarith)
  have hr := miracle_rho_derivative hz
  have hd := (((hasDerivAt_const z (3:ℂ)).div hr hn).const_add ((L:ℂ)-2)).div_const ((L:ℂ)+1)
  unfold miracleTheta
  change z*deriv (miracleSeed L) z = _
  rw [show deriv (miracleSeed L) z =
    (-(3*deriv physicalComplexRho z)/physicalComplexRho z^2)/((L:ℂ)+1) by
      convert hd.deriv using 1
      rw [hr.deriv]
      ring]
  calc
    _ = -3*(z*deriv physicalComplexRho z)/(((L:ℂ)+1)*physicalComplexRho z^2) := by
      field_simp [hn,hden]
      <;> ring
    _ = _ := by
      rw [miracle_rho_theta hz]
      field_simp [hn,hden]
      <;> ring_nf
      <;> simp

theorem miracle_seed_theta_twice {L : ℝ} (hL : 6 ≤ L) {z : ℂ} (hz : ‖z‖ < 1) :
    miracleTheta (miracleTheta (miracleSeed L)) z =
      3*(physicalComplexRho z-1)*(2*physicalComplexRho z-3)/
        (((L:ℂ)+1)*physicalComplexRho z^5) := by
  have hn := physical_complex_rho_ne_zero z hz
  have hden : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by linarith)
  let B : ℂ → ℂ := fun w => -3*(physicalComplexRho w-1)/(((L:ℂ)+1)*physicalComplexRho w^3)
  have he : miracleTheta (miracleSeed L) =ᶠ[𝓝 z] B := by
    filter_upwards [(continuous_norm.continuousAt.tendsto).eventually (eventually_lt_nhds hz)] with w hw
    exact miracle_seed_theta hL hw
  have hr := miracle_rho_derivative hz
  have hb : HasDerivAt B _ z :=
    ((hr.sub_const 1).const_mul (-3)).div ((hr.pow 3).const_mul ((L:ℂ)+1))
      (mul_ne_zero hden (pow_ne_zero 3 hn))
  have hbd : deriv B z = 3*(2*physicalComplexRho z-3)*deriv physicalComplexRho z/
      (((L:ℂ)+1)*physicalComplexRho z^4) := by
    rw [hb.deriv,hr.deriv]
    field_simp [hn,hden,Complex.exp_ne_zero]
    <;> ring
  change z*deriv (miracleTheta (miracleSeed L)) z = _
  rw [he.deriv_eq,hbd]
  calc
    _ = 3*(2*physicalComplexRho z-3)*(z*deriv physicalComplexRho z)/
        (((L:ℂ)+1)*physicalComplexRho z^4) := by
      field_simp [hn,hden]
      <;> ring
    _ = _ := by
      rw [miracle_rho_theta hz]
      field_simp [hn,hden]
      <;> ring_nf
      <;> simp

/-- Actual analytic seed solves the resonant reduced equation, including z=0. -/
theorem miracle_seed_euler_equation {L : ℝ} (hL : 6 ≤ L) {z : ℂ} (hz : ‖z‖ < 1) :
    miracleTheta (miracleTheta (miracleSeed L)) z-
      (2*(darbouxGamma L:ℂ))*miracleTheta (miracleSeed L) z =
        physicalComplexRW L z*miracleSeed L z := by
  rw [miracle_seed_theta_twice hL hz,miracle_seed_theta hL hz]
  have hn := physical_complex_rho_ne_zero z hz
  have hden : (L:ℂ)+1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by linarith)
  unfold physicalComplexRW complexRWPotential miracleSeed darbouxGamma
  push_cast
  field_simp [hn,hden]
  <;> ring

end RWZ
