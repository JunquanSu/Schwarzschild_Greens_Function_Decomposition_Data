import RWZ.ComplexHorizonBoundary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Cumulative absolute mass for the actual complex horizon Volterra series.
No new physical solution or replacement iterate is defined here.
-/
namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

noncomputable def partialMass (V : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ u in Iic X, |V u|

theorem partialMass_nonneg (V : ℝ → ℝ) (X : ℝ) : 0 ≤ partialMass V X :=
  integral_nonneg (fun u => abs_nonneg (V u))

theorem partialMass_le {V : ℝ → ℝ} (hV : Integrable V) (X : ℝ) :
    partialMass V X ≤ potentialMass V :=
  setIntegral_le_integral hV.abs (Eventually.of_forall (fun u => abs_nonneg (V u)))

theorem partialMass_hasDeriv {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (X : ℝ) : HasDerivAt (partialMass V) |V X| X := by
  have he : partialMass V =
      (fun Y => (∫ u in Iic X, |V u|)+(∫ u in X..Y, |V u|)) := by
    funext Y
    exact sub_eq_iff_eq_add'.mp
      (intervalIntegral.integral_Iic_sub_Iic hV.abs.integrableOn hV.abs.integrableOn)
  rw [he]
  exact ((hVc.abs.integral_hasStrictDerivAt X X).hasDerivAt).const_add _

theorem partialMass_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) :
    Continuous (partialMass V) :=
  continuous_iff_continuousAt.mpr (fun X => (partialMass_hasDeriv hV hVc X).continuousAt)

theorem partialMass_atBot {V : ℝ → ℝ} (hV : Integrable V) :
    Tendsto (partialMass V) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun X => (Iic X).indicator (fun u => |V u|)
  have hm (X : ℝ) : AEStronglyMeasurable (F X) :=
    hV.abs.aestronglyMeasurable.indicator measurableSet_Iic
  have hb (X u : ℝ) : ‖F X u‖ ≤ |V u| := by
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · simp [indicator_of_mem hu, Real.norm_eq_abs]
    · simpa only [indicator_of_not_mem hu, Real.norm_eq_abs, abs_zero] using abs_nonneg (V u)
  have hl (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot u] with X hX
    exact (indicator_of_not_mem (show u ∉ Iic X from not_le.mpr hX) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence (fun u => |V u|)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    hV.abs (Eventually.of_forall hl)
  simp only [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall (fun X => by
    dsimp [F,partialMass]
    rw [integral_indicator measurableSet_Iic]))

theorem massMoment_integrable {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (n : ℕ) : Integrable (fun u => |V u| * (partialMass V u)^n) := by
  have hc := (partialMass_continuous hV hVc).pow n
  have hb (u : ℝ) : ‖(partialMass V u)^n‖ ≤ (potentialMass V)^n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (partialMass_nonneg V u) n)]
    exact pow_le_pow_left₀ (partialMass_nonneg V u) (partialMass_le hV u) n
  simpa only [mul_comm] using hV.abs.bdd_mul hc.aestronglyMeasurable ⟨_,hb⟩

/-- The ordered-integral factorial comes from the actual primitive M:
integral |V| M^n = M^(n+1)/(n+1), not an assumed iterate bound. -/
theorem massMoment {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (n : ℕ) (X : ℝ) :
    (∫ u in Iic X, |V u| * (partialMass V u)^n) =
      (partialMass V X)^(n+1)/(n+1:ℕ) := by
  have hd (u : ℝ) : HasDerivAt
      (fun t => (partialMass V t)^(n+1)/(n+1:ℕ))
      (|V u| * (partialMass V u)^n) u := by
    convert ((partialMass_hasDeriv hV hVc u).pow (n+1)).div_const ((n+1:ℕ):ℝ) using 1
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have ht := ((partialMass_atBot hV).pow (n+1)).div_const ((n+1:ℕ):ℝ)
  simp only [zero_pow (Nat.succ_ne_zero n),zero_div] at ht
  have hi := integral_Iic_of_hasDerivAt_of_tendsto' (a:=X)
    (fun u _ => hd u) (massMoment_integrable hV hVc n).integrableOn ht
  simpa only [sub_zero] using hi

end RWZ.GreenKernel.Volt
