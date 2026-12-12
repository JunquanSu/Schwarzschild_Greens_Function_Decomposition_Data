import RWZ.RetardedInverseTimeRectangle

namespace RWZ.RetardedInverseTime
open Set Filter Complex MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 1600000

/-- A genuine horizontal side bound, with no integrability premise hidden.
Analyticity later supplies its ordinary continuous integral as well. -/
theorem horizontal_bound (f : ℂ → ℂ) (c b y K : ℝ)
    (hb : ∀ x∈uIcc c b, ‖f ((x:ℂ)+(y:ℂ)*I)‖≤K) :
    ‖horizontal f c b y‖≤K*|b-c| :=
  intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => hb x (uIoc_subset_uIcc hx))

/-- Quadratic decay on a fixed strip removes an ACTUAL horizontal
rectangle side. y may be R or -R; its length stays |b-c|. -/
theorem horizontal_decay (f : ℂ → ℂ) (c b K : ℝ) (y : ℝ → ℝ)
    (hb : ∀ᶠ R:ℝ in atTop, ∀ x∈uIcc c b,
      ‖f ((x:ℂ)+(y R:ℂ)*I)‖≤K/R^2) :
    Tendsto (fun R => horizontal f c b (y R)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R:ℝ => K/R^2*|b-c|) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.pow 2).const_mul K).mul_const |b-c|
    simpa [div_eq_mul_inv,inv_pow] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  exact hb.mono (fun R hR => horizontal_bound f c b (y R) (K/R^2) hR)

/-- Whole vertical-line shift derived from finite genuine Cauchy
rectangles, whole-line L1 and horizontal O(R^-2). No shift equality or
endpoint-vanishing conclusion is a hypothesis. -/
theorem integral_shift (f : ℂ → ℂ) {c b : ℝ} (hc : 0<c) (hb : 0<b)
    (hf : DifferentiableOn ℂ f {s:ℂ | 0<s.re})
    (hci : Integrable (fun ξ => f (lineS c ξ)))
    (hbi : Integrable (fun ξ => f (lineS b ξ)))
    (hstrip : ∃ K:ℝ, ∀ᶠ R:ℝ in atTop, ∀ x∈uIcc c b,
      ‖f ((x:ℂ)+(R:ℂ)*I)‖≤K/R^2 ∧ ‖f ((x:ℂ)-(R:ℂ)*I)‖≤K/R^2) :
    (∫ ξ:ℝ, f (lineS c ξ)) = ∫ ξ:ℝ, f (lineS b ξ) := by
  obtain ⟨K,hK⟩ := hstrip
  have htop := horizontal_decay f c b K id
    (hK.mono (fun R hR x hx => (hR x hx).1))
  have hbot := horizontal_decay f c b K (fun R=> -R) (by
    filter_upwards [hK] with R hR x hx
    simpa only [Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using (hR x hx).2)
  have hcl := intervalIntegral_tendsto_integral hci
    (show Tendsto (fun R:ℝ => -R) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id
  have hbl := intervalIntegral_tendsto_integral hbi
    (show Tendsto (fun R:ℝ => -R) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id
  have hleft := hbl.sub hcl
  have hright := (hbot.sub htop).const_mul I
  have he (R:ℝ) : vertical f b R-vertical f c R =
      I*(horizontal f c b (-R)-horizontal f c b R) := by
    apply rectangle_identity
    apply hf.mono
    intro z hz
    exact lt_of_lt_of_le (lt_min hc hb) hz.1.1
  have hfinal := tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall (fun R => (he R).symm)))
  simp only [sub_self,mul_zero] at hfinal
  exact (sub_eq_zero.mp hfinal).symm

end RWZ.RetardedInverseTime
