import RWZ.HorizonMonodromyGap
import RWZ.HorizonLowerPropagationEnergy
import RWZ.PhysicalFrobeniusPropagationFlow

/-! The sharp energy estimate for the actual constructed complex-spatial
propagator. The generator is integrated by the existing Peano--Baker series;
no propagation map or spectral-state bound is assumed. -/
namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_monodromy_energy_growth (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w)
    {q p : ℝ → ℂ}
    (hq : ∀ t, HasDerivAt q (k*p t) t)
    (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t)
    (T : ℝ) (hT : 0 ≤ T) :
    horizonLowerEnergy (q T) (p T) ≤ horizonLowerEnergy (q 0) (p 0)*
      Real.exp (2 * |k.re| * T+∫ t in (0:ℝ)..T, ‖w t‖) := by
  let E := fun t => horizonLowerEnergy (q t) (p t)
  let D := fun t => horizonLowerEnergyDerivative k (w t) (q t) (p t)
  let c := fun t => 2 * |k.re| + ‖w t‖
  let P := fun t => 2 * |k.re| * t+(∫ u in (0:ℝ)..t, ‖w u‖)
  let F := fun t => Real.exp (-P t)*E t
  let G := fun t => Real.exp (-P t)*(D t-c t*E t)
  have hE (t : ℝ) : HasDerivAt E (D t) t := horizon_lower_energy_hasDerivAt (hq t) (hp t)
  have hP (t : ℝ) : HasDerivAt P (c t) t := by
    simpa only [P,c,mul_one,id_eq] using ((hasDerivAt_id t).const_mul (2 * |k.re|)).add
      ((hw.norm).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    convert ((hP t).neg.exp).mul (hE t) using 1
    dsimp [F,G]
    ring
  have hG (t : ℝ) : G t ≤ 0 := by
    have hb := horizon_lower_energy_derivative_bound k (w t) (q t) (p t)
    have hd : D t ≤ c t*E t := (le_abs_self _).trans hb
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hd)
  have hanti : AntitoneOn F (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hG t)
  have hle := hanti (show (0:ℝ) ∈ Ici 0 by simp) hT hT
  have hP0 : P 0 = 0 := by simp [P]
  have hF0 : F 0 = E 0 := by dsimp only [F]; rw [hP0]; simp
  rw [hF0] at hle
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (P T)).le
  dsimp only [F] at hm
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hm
  simpa only [E,P,mul_comm] using hm

noncomputable def horizonMonodromySwap : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

noncomputable def horizonMonodromyGenerator (k : ℂ) (w : ℝ → ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  k • horizonMonodromySwap+w t • radialPotentialState

theorem horizon_monodromy_generator_apply (k : ℂ) (w : ℝ → ℂ) (t : ℝ) (v : RadialState) :
    horizonMonodromyGenerator k w t v = (k*v.2,k*v.1+w t*v.1) := by
  simp [horizonMonodromyGenerator,horizonMonodromySwap,radialPotentialState,add_mul]

theorem horizon_monodromy_generator_continuous (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w) :
    Continuous (horizonMonodromyGenerator k w) := by
  unfold horizonMonodromyGenerator
  fun_prop

theorem horizon_monodromy_propagator_energy (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w)
    (v : RadialState) (T : ℝ) (hT : 0 ≤ T) :
    let P := propagationSeries (horizonMonodromyGenerator k w)
    horizonLowerEnergy (P T v).1 (P T v).2 ≤ horizonLowerEnergy v.1 v.2*
      Real.exp (2 * |k.re| * T+∫ t in (0:ℝ)..T, ‖w t‖) := by
  let P := propagationSeries (horizonMonodromyGenerator k w)
  have hd (t : ℝ) : HasDerivAt (fun u => P u v)
      (k*(P t v).2,k*(P t v).1+w t*(P t v).1) t := by
    simpa only [horizon_monodromy_generator_apply] using
      propagation_action_derivative (horizon_monodromy_generator_continuous k hw) v t
  have he := horizon_monodromy_energy_growth k hw (fun t => (hd t).fst) (fun t => (hd t).snd) T hT
  have hzero : P 0 v = v := by
    simp only [P,propagation_series_initial,ContinuousLinearMap.id_apply]
  dsimp only
  simpa only [hzero] using he

end RWZ
