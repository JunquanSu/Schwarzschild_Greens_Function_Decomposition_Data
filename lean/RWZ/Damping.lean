import RWZ.Arc

namespace RWZ
open Real Filter
open scoped Topology

/-- The precise Cartan-type loss in the source is sublinear for every beta>0. -/
theorem cartan_loss_sublinear (C β : ℝ) (hβ : 0 < β) :
    Tendsto (fun R : ℝ => (C*R^(1-β)*log R)/R) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.const_mul C
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Real.rpow_sub hR, Real.rpow_one]
  field_simp
  ring

/-- Damping beats an arbitrary sublinear logarithmic loss on a strip whose
height b is at least kappa R. No RWZ kernel estimate is smuggled in. -/
theorem sublinear_loss_damped {loss b : ℝ → ℝ} {δ κ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hloss : Tendsto (fun R => loss R/R) atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, κ*R ≤ b R) :
    Tendsto (fun R => exp (-δ*b R+loss R)) atTop (𝓝 0) := by
  have hm : 0 < δ*κ/2 := by positivity
  have he : ∀ᶠ R in atTop, loss R/R < δ*κ/2 := hloss.eventually (gt_mem_nhds hm)
  apply _root_.squeeze_zero' (g := fun R => exp (-((δ*κ/2)*R)))
    (Eventually.of_forall fun R => (exp_pos _).le) ?_ ?_
  · filter_upwards [he,hb,eventually_gt_atTop (0:ℝ)] with R hL hB hR
    have hL' := (div_lt_iff₀ hR).mp hL
    apply exp_le_exp.mpr
    nlinarith
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)

/-- The source's particular R^(1-beta) log R loss is defeated by every strict gap. -/
theorem cartan_loss_damped (C β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => exp (-δ*R+C*R^(1-β)*log R)) atTop (𝓝 0) := by
  apply sublinear_loss_damped (κ := 1) hδ zero_lt_one (cartan_loss_sublinear C β hβ)
  exact Eventually.of_forall fun R => by simp
end RWZ
