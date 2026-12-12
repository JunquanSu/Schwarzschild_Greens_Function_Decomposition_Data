import RWZ.NonLatticeCutPoleFarAnalytic

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Metric Complex NegativeRadialJost
open scoped Topology

theorem envelope_equation {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    envelope L β r=1+action L β (envelope L β) r := by
  let k := contraction L β (cutoff L β)
  let F : ℕ→ℝ→ℂ := fun n t=>kernel β r t*measureCoefficient L (r-(t:ℂ))*term L β n (r-(t:ℂ))
  have hc := contraction_control hL hβ
  have hk1 : k<1 := by dsimp [k];linarith [hc.2]
  have hg := (hasSum_geometric_of_lt_one hc.1 hk1).summable
  have ht := term_control hL (cutoff_ge_one L β) hβ
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (action_integrable_norm_bound hL (cutoff_ge_one L β) hβ (ht n).1.continuousOn (ht n).2 hr).1
  have hb (n : ℕ) : (∫t in Ioi 0,‖F n t‖)≤k^(n+1) :=
    (action_integrable_norm_bound hL (cutoff_ge_one L β) hβ (ht n).1.continuousOn (ht n).2 hr).2.trans_eq (by
      dsimp [k]
      rw [pow_succ]
      unfold contraction
      ring)
  have hs : Summable (fun n=>∫t in Ioi 0,‖F n t‖) :=
    Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun t=>norm_nonneg _)) hb
      ((summable_nat_add_iff 1).mpr hg)
  have hswap := integral_tsum_of_summable_integral_norm hi hs
  have hseries : Summable (fun n=>term L β n r) :=
    Summable.of_norm_bounded _ hg (fun n=>(ht n).2 r hr)
  unfold envelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑'n,∫t in Ioi 0,F n t)=_
  rw [hswap]
  simp only [F,action,tsum_mul_left]

theorem envelope_le_two {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) : ‖envelope L β r‖≤2 := by
  apply ((envelope_analytic_bound hL hβ).2 r hr).trans
  have hc := contraction_control hL hβ
  simpa only [one_div,inv_div,inv_one,mul_one,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : 0<(1/2:ℝ))
      (by linarith [hc.2] : (1/2:ℝ)≤1-contraction L β (cutoff L β)))

/-- A genuine far-halfplane estimate on the constructed envelope. It is
uniform in the imaginary part; it is not an assumed WKB remainder. -/
theorem envelope_value_error {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r.re< -2*cutoff L β) :
    ‖envelope L β r-1‖≤8*(L+3)/(β*(-r.re)) := by
  let A := -r.re/2
  have hcut := cutoff_ge_one L β
  have hA : cutoff L β≤A := by dsimp [A];linarith
  have hA1 : 1≤A := hcut.trans hA
  have hrr : r∈domain A := by change r.re< -A;dsimp [A];linarith
  have hsub : domain A⊆domain (cutoff L β) := by
    intro z hz
    change z.re< -cutoff L β
    have : z.re< -A := hz
    linarith
  have hc : ContinuousOn (envelope L β) (domain A) :=
    (envelope_analytic_bound hL hβ).1.continuousOn.mono hsub
  have hb : ∀z∈domain A,‖envelope L β z‖≤2 := fun z hz=>envelope_le_two hL hβ (hsub hz)
  rw [envelope_equation hL hβ (hsub hrr),add_sub_cancel_left]
  apply (action_integrable_bound hL hA1 hβ hc hb hrr).2.trans_eq
  dsimp [A]
  ring

theorem envelope_negative_real_unit {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    Tendsto (fun x : ℝ=>envelope L β (-(x:ℂ))) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun x : ℝ=>8*(L+3)/(β*x)) atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x:=8*(L+3)/β)).mul
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0))
    convert (hi : Tendsto (fun x : ℝ=>(8*(L+3)/β)*x⁻¹) atTop (𝓝 ((8*(L+3)/β)*0))) using 1
    · ext x;ring
    · ring
  apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ he
  filter_upwards [eventually_gt_atTop (2*cutoff L β)] with x hx
  have hh : (-(x:ℂ)).re< -2*cutoff L β := by simp only [neg_re,ofReal_re];linarith
  simpa only [neg_re,ofReal_re,neg_neg] using envelope_value_error hL hβ hh

end RWZ.NonLatticeCutPole.Far
