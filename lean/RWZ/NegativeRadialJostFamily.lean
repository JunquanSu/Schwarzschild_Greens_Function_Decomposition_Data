import RWZ.NegativeRadialJostAnalytic

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Metric Complex
open scoped Topology

theorem envelope_equation {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    envelope L N r=1+action L N (envelope L N) r := by
  let k := contraction L N (cutoff L N)
  let F : ℕ→ℝ→ℂ := fun n t=>kernel N r t*measureCoefficient L (r-(t:ℂ))*term L N n (r-(t:ℂ))
  have hc := contraction_control hL hN
  have hk1 : k<1 := by dsimp [k];linarith [hc.2]
  have hg := (hasSum_geometric_of_lt_one hc.1 hk1).summable
  have ht := term_control hL (cutoff_ge_one L N) hN
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (action_integrable_norm_bound hL (cutoff_ge_one L N) hN (ht n).1.continuousOn (ht n).2 hr).1
  have hb (n : ℕ) : (∫t in Ioi 0,‖F n t‖)≤k^(n+1) :=
    (action_integrable_norm_bound hL (cutoff_ge_one L N) hN (ht n).1.continuousOn (ht n).2 hr).2.trans_eq (by
      dsimp [k]
      rw [pow_succ]
      unfold contraction
      ring)
  have hs : Summable (fun n=>∫t in Ioi 0,‖F n t‖) :=
    Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun t=>norm_nonneg _)) hb
      ((summable_nat_add_iff 1).mpr hg)
  have hswap := integral_tsum_of_summable_integral_norm hi hs
  have hseries : Summable (fun n=>term L N n r) :=
    Summable.of_norm_bounded _ hg (fun n=>(ht n).2 r hr)
  unfold envelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑'n,∫t in Ioi 0,F n t)=_
  rw [hswap]
  simp only [F,action,tsum_mul_left]

theorem envelope_le_two {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) : ‖envelope L N r‖≤2 := by
  apply ((envelope_analytic_bound hL hN).2 r hr).trans
  have hc := contraction_control hL hN
  simpa only [one_div,inv_div,inv_one,mul_one,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : 0<(1/2:ℝ))
      (by linarith [hc.2] : (1/2:ℝ)≤1-contraction L N (cutoff L N)))

/-- A genuine far-halfplane estimate on the constructed envelope. It is
uniform in the imaginary part; it is not an assumed WKB remainder. -/
theorem envelope_value_error {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r.re< -2*cutoff L N) :
    ‖envelope L N r-1‖≤8*(L+3)/((N:ℝ)*(-r.re)) := by
  let A := -r.re/2
  have hcut := cutoff_ge_one L N
  have hA : cutoff L N≤A := by dsimp [A];linarith
  have hA1 : 1≤A := hcut.trans hA
  have hrr : r∈domain A := by change r.re< -A;dsimp [A];linarith
  have hsub : domain A⊆domain (cutoff L N) := by
    intro z hz
    change z.re< -cutoff L N
    have : z.re< -A := hz
    linarith
  have hc : ContinuousOn (envelope L N) (domain A) :=
    (envelope_analytic_bound hL hN).1.continuousOn.mono hsub
  have hb : ∀z∈domain A,‖envelope L N z‖≤2 := fun z hz=>envelope_le_two hL hN (hsub hz)
  rw [envelope_equation hL hN (hsub hrr),add_sub_cancel_left]
  apply (action_integrable_bound hL hA1 hN hc hb hrr).2.trans_eq
  dsimp [A]
  ring

theorem envelope_negative_real_unit {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    Tendsto (fun x : ℝ=>envelope L N (-(x:ℂ))) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun x : ℝ=>8*(L+3)/((N:ℝ)*x)) atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x:=8*(L+3)/(N:ℝ))).mul
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0))
    convert (hi : Tendsto (fun x : ℝ=>(8*(L+3)/(N:ℝ))*x⁻¹) atTop (𝓝 ((8*(L+3)/(N:ℝ))*0))) using 1
    · ext x;ring
    · ring
  apply squeeze_zero' (Eventually.of_forall (fun x=>norm_nonneg _)) _ he
  filter_upwards [eventually_gt_atTop (2*cutoff L N)] with x hx
  have hh : (-(x:ℂ)).re< -2*cutoff L N := by simp only [neg_re,ofReal_re];linarith
  simpa only [neg_re,ofReal_re,neg_neg] using envelope_value_error hL hN hh

end RWZ.NegativeRadialJost
