import RWZ.HorizonFluxControl
import Mathlib.Analysis.Calculus.MeanValue

namespace RWZ
open Real MeasureTheory Filter
open scoped Topology

theorem horizon_normalized_decay {ν C : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hC : C ≠ 0)
    (hl : Tendsto (fun X => f X/(C*exp (ν*X/2))) atBot (𝓝 1)) :
    Tendsto f atBot (𝓝 0) := by
  have hx : Tendsto (fun X : ℝ => ν*X/2) atBot atBot := by
    have h := (tendsto_const_mul_atBot_of_pos (show 0 < ν/2 from div_pos hν (by norm_num))).mpr
      (tendsto_id : Tendsto (fun X : ℝ => X) atBot atBot)
    convert h using 1 <;> ext X <;> dsimp <;> ring
  have he := (tendsto_exp_atBot.comp hx).const_mul C
  have h := hl.mul he
  simp only [mul_zero,one_mul] at h
  exact h.congr' (Eventually.of_forall (fun X => div_mul_cancel₀ (f X) (mul_ne_zero hC (exp_ne_zero _))))

/-- Uniqueness of the positive-axis classical horizon solution with its full
unit-normalized state. The competing function is required to solve the ODE
and boundary problem, not to satisfy the desired high-frequency estimate. -/
theorem horizon_in_ode_unique {ν : ℝ} {V f : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V)
    (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) ((ν^2/4+V X)*f X) X)
    (hfunit : Tendsto (fun X => f X/exp (ν*X/2)) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/((ν/2)*exp (ν*X/2))) atBot (𝓝 1)) :
    f = horizonIN V ν := by
  let H := horizonIN V ν
  have hHd (X : ℝ) : HasDerivAt H (deriv H X) X := by
    have hh := horizon_in_derivative hν hV hpos hsmall hVc X
    change HasDerivAt (horizonIN V ν) (deriv (horizonIN V ν) X) X
    rw [hh.deriv]
    exact hh
  have hHdd := horizon_in_second_derivative hν hV hpos hsmall hVc
  have hHp (X : ℝ) : 0 < H X := by
    have hc := (horizon_envelope_control hν hV hpos hsmall).2 X
    exact mul_pos (exp_pos _) (by linarith : 0 < horizonEnvelope V ν X)
  have hHunit := horizon_in_unit_boundary hν hV hpos hsmall
  have hHpunit := horizon_in_derivative_unit_boundary hν hV hpos hsmall hVc
  have hhalf : ν/2 ≠ 0 := ne_of_gt (div_pos hν (by norm_num))
  have hfzero : Tendsto f atBot (𝓝 0) := by
    apply horizon_normalized_decay hν one_ne_zero
    simpa only [one_mul] using hfunit
  have hfpzero := horizon_normalized_decay hν hhalf hfpunit
  have hHzero : Tendsto H atBot (𝓝 0) := by
    apply horizon_normalized_decay hν one_ne_zero
    simpa only [one_mul] using hHunit
  have hHpzero := horizon_normalized_decay hν hhalf hHpunit
  let W : ℝ → ℝ := fun X => deriv f X*H X-f X*deriv H X
  have hWd (X : ℝ) : HasDerivAt W 0 X := by
    have hd := ((hfdd X).mul (hHd X)).sub ((hfd X).mul (hHdd X))
    convert hd using 1
    dsimp [H]
    ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hfpzero.mul hHzero).sub (hfzero.mul hHpzero)
  have hWzero (X : ℝ) : W X = 0 := by
    have hc (Y : ℝ) : W Y = W X := is_const_of_deriv_eq_zero
      (fun Y => (hWd Y).differentiableAt) (fun Y => (hWd Y).deriv) Y X
    have hl : Tendsto W atBot (𝓝 (W X)) := tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
    exact tendsto_nhds_unique hl hWlim
  have hqd (X : ℝ) : HasDerivAt (fun Y => f Y/H Y) 0 X := by
    have hd := (hfd X).div (hHd X) (ne_of_gt (hHp X))
    convert hd using 1
    change 0 = (deriv f X*H X-f X*deriv H X)/(H X)^2
    rw [show deriv f X*H X-f X*deriv H X = 0 from hWzero X,zero_div]
  have hqlim : Tendsto (fun X => f X/H X) atBot (𝓝 1) := by
    have hl := hfunit.div hHunit one_ne_zero
    simp only [div_self one_ne_zero] at hl
    apply hl.congr'
    filter_upwards [] with X
    dsimp [H]
    field_simp
  have hqone (X : ℝ) : f X/H X = 1 := by
    have hc (Y : ℝ) : f Y/H Y = f X/H X := is_const_of_deriv_eq_zero
      (fun Y => (hqd Y).differentiableAt) (fun Y => (hqd Y).deriv) Y X
    have hl : Tendsto (fun Y => f Y/H Y) atBot (𝓝 (f X/H X)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
    exact tendsto_nhds_unique hl hqlim
  funext X
  exact (div_eq_one_iff_eq (ne_of_gt (hHp X))).mp (hqone X)
end RWZ
