import RWZ.NegativeRadialJostAction
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Metric Complex
open scoped Topology

theorem action_analytic {L A M : ℝ} {N : ℕ} {f : ℂ→ℂ}
    (hL : 0≤L) (hA : 1≤A) (hN : 0<N)
    (hf : AnalyticOnNhd ℂ f (domain A)) (hb : ∀r∈domain A,‖f r‖≤M) :
    AnalyticOnNhd ℂ (action L N f) (domain A) := by
  apply DifferentiableOn.analyticOnNhd _ (domain_open A)
  intro w hw
  obtain ⟨a,ha,hball⟩ := complex_horizon_buffered_ball (domain_open A) hw
  let F : ℂ→ℝ→ℂ := fun r=> (Ioi (0:ℝ)).indicator
    (fun t=>kernel N r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ)))
  let D : ℝ := (2/(N:ℝ))*(L+3)*M
  have hm (r : ℂ) (hr : r∈domain A) : AEStronglyMeasurable (F r) := by
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((density_continuous L N (by linarith) hf.continuousOn hr).aestronglyMeasurable
        measurableSet_Ioi)
  have hd (t : ℝ) : DifferentiableOn ℂ (fun r=>F r t) (domain A) := by
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [F,indicator_of_mem ht]
      intro r hr
      have hr0 : r.re<0 := by have : r.re< -A := hr;linarith
      have hs : r-(t:ℂ)∈domain A := shifted_left hr (le_of_lt ht)
      have hg : AnalyticAt ℂ (fun r : ℂ=>r-(t:ℂ)) r := analyticAt_id.sub analyticAt_const
      have hm := (measure_analytic L (far_radial_nonzero (by linarith) hs)).comp (f:=fun r : ℂ=>r-(t:ℂ)) hg
      have hf' := (hf _ hs).comp (f:=fun r : ℂ=>r-(t:ℂ)) hg
      exact (((kernel_analytic N t hr0).mul hm).mul hf').differentiableAt.differentiableWithinAt
    · simp only [F,indicator_of_not_mem ht]
      exact differentiableOn_const _
  have hmajor : Integrable (fun t=>D*majorant A t) :=
    (majorant_integral (by linarith : 0<A)).1.const_mul D
  have hbound (r : ℂ) (hr : r∈closedBall w (2*a)) (t : ℝ) : ‖F r t‖≤D*majorant A t := by
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [F,majorant,indicator_of_mem ht]
      simpa only [D,div_eq_mul_inv,mul_assoc,one_mul] using density_bound hL hA hN hb (hball hr) ht
    · simp [F,majorant,ht]
  have heq : (fun r=>∫t,F r t)=action L N f := by
    funext r
    exact integral_indicator measurableSet_Ioi
  rw [←heq]
  exact (ExteriorCollar.local_integral_differentiable (domain_open A) ha hball
    hm hd hmajor hbound).differentiableWithinAt

noncomputable def contraction (L : ℝ) (N : ℕ) (A : ℝ) : ℝ := 2*(L+3)/((N:ℝ)*A)

noncomputable def term (L : ℝ) (N : ℕ) : ℕ→ℂ→ℂ
  | 0 => fun _=>1
  | n+1 => action L N (term L N n)

theorem term_control {L A : ℝ} {N : ℕ} (hL : 0≤L) (hA : 1≤A) (hN : 0<N) :
    ∀n,AnalyticOnNhd ℂ (term L N n) (domain A) ∧
      ∀r∈domain A,‖term L N n r‖≤contraction L N A^n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _=>analyticAt_const,?_⟩
    intro r hr
    simp [term]
  | succ n ih =>
    refine ⟨action_analytic hL hA hN ih.1 ih.2,?_⟩
    intro r hr
    exact (action_integrable_bound hL hA hN ih.1.continuousOn ih.2 hr).2.trans_eq (by
      rw [pow_succ]
      unfold contraction
      ring)

noncomputable def cutoff (L : ℝ) (N : ℕ) : ℝ := max 1 (8*(L+3)/(N:ℝ))

theorem cutoff_ge_one (L : ℝ) (N : ℕ) : 1≤cutoff L N := le_max_left _ _

theorem contraction_control {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    0≤contraction L N (cutoff L N) ∧ contraction L N (cutoff L N)≤1/4 := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have ha := cutoff_ge_one L N
  have ht : 8*(L+3)≤(N:ℝ)*cutoff L N := by
    have h := (div_le_iff₀ hn).mp (le_max_right 1 (8*(L+3)/(N:ℝ)))
    simpa only [cutoff,mul_comm] using h
  constructor
  · unfold contraction;positivity
  · unfold contraction
    apply (div_le_iff₀ (mul_pos hn (by linarith))).mpr
    nlinarith

noncomputable def envelope (L : ℝ) (N : ℕ) (r : ℂ) : ℂ := ∑'n,term L N n r

theorem envelope_analytic_bound {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (envelope L N) (domain (cutoff L N)) ∧
      ∀r∈domain (cutoff L N),‖envelope L N r‖≤(1-contraction L N (cutoff L N))⁻¹ := by
  have hc := contraction_control hL hN
  have hc1 : contraction L N (cutoff L N)<1 := by linarith [hc.2]
  have hg := hasSum_geometric_of_lt_one hc.1 hc1
  have hd := term_control hL (cutoff_ge_one L N) hN
  constructor
  · apply DifferentiableOn.analyticOnNhd _ (domain_open _)
    exact Complex.differentiableOn_tsum_of_summable_norm hg.summable
      (fun n=>(hd n).1.differentiableOn) (domain_open _) (fun n=>(hd n).2)
  · intro r hr
    exact tsum_of_norm_bounded hg (fun n=>(hd n).2 r hr)

end RWZ.NegativeRadialJost
