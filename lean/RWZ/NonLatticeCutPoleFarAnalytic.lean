import RWZ.NonLatticeCutPoleFarAction
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Metric Complex NegativeRadialJost
open scoped Topology

theorem action_analytic {L A M : ℝ} {β : ℝ} {f : ℂ→ℂ}
    (hL : 0≤L) (hA : 1≤A) (hβ : 0<β)
    (hf : AnalyticOnNhd ℂ f (domain A)) (hb : ∀r∈domain A,‖f r‖≤M) :
    AnalyticOnNhd ℂ (action L β f) (domain A) := by
  apply DifferentiableOn.analyticOnNhd _ (domain_open A)
  intro w hw
  obtain ⟨a,ha,hball⟩ := complex_horizon_buffered_ball (domain_open A) hw
  let F : ℂ→ℝ→ℂ := fun r=> (Ioi (0:ℝ)).indicator
    (fun t=>kernel β r t*measureCoefficient L (r-(t:ℂ))*f (r-(t:ℂ)))
  let D : ℝ := (2/β)*(L+3)*M
  have hm (r : ℂ) (hr : r∈domain A) : AEStronglyMeasurable (F r) := by
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((density_continuous L β (by linarith) hf.continuousOn hr).aestronglyMeasurable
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
      exact (((kernel_analytic β t ht.le hr0).mul hm).mul hf').differentiableAt.differentiableWithinAt
    · simp only [F,indicator_of_not_mem ht]
      exact differentiableOn_const _
  have hmajor : Integrable (fun t=>D*majorant A t) :=
    (majorant_integral (by linarith : 0<A)).1.const_mul D
  have hbound (r : ℂ) (hr : r∈closedBall w (2*a)) (t : ℝ) : ‖F r t‖≤D*majorant A t := by
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [F,majorant,indicator_of_mem ht]
      simpa only [D,div_eq_mul_inv,mul_assoc,one_mul] using density_bound hL hA hβ hb (hball hr) ht
    · simp [F,majorant,ht]
  have heq : (fun r=>∫t,F r t)=action L β f := by
    funext r
    exact integral_indicator measurableSet_Ioi
  rw [←heq]
  exact (ExteriorCollar.local_integral_differentiable (domain_open A) ha hball
    hm hd hmajor hbound).differentiableWithinAt

noncomputable def contraction (L : ℝ) (β : ℝ) (A : ℝ) : ℝ := 2*(L+3)/(β*A)

noncomputable def term (L : ℝ) (β : ℝ) : ℕ→ℂ→ℂ :=
  Nat.rec (fun _=>1) (fun _ f=>action L β f)

theorem term_control {L A : ℝ} {β : ℝ} (hL : 0≤L) (hA : 1≤A) (hβ : 0<β) :
    ∀n,AnalyticOnNhd ℂ (term L β n) (domain A) ∧
      ∀r∈domain A,‖term L β n r‖≤contraction L β A^n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _=>analyticAt_const,?_⟩
    intro r hr
    simp [term]
  | succ n ih =>
    refine ⟨action_analytic hL hA hβ ih.1 ih.2,?_⟩
    intro r hr
    exact (action_integrable_bound hL hA hβ ih.1.continuousOn ih.2 hr).2.trans_eq (by
      rw [pow_succ]
      unfold contraction
      ring)

noncomputable def cutoff (L : ℝ) (β : ℝ) : ℝ := max 1 (8*(L+3)/β)

theorem cutoff_ge_one (L : ℝ) (β : ℝ) : 1≤cutoff L β := le_max_left _ _

theorem contraction_control {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    0≤contraction L β (cutoff L β) ∧ contraction L β (cutoff L β)≤1/4 := by
  have hn : 0<β := hβ
  have ha := cutoff_ge_one L β
  have ht : 8*(L+3)≤β*cutoff L β := by
    have h := (div_le_iff₀ hn).mp (le_max_right 1 (8*(L+3)/β))
    simpa only [cutoff,mul_comm] using h
  constructor
  · unfold contraction;positivity
  · unfold contraction
    apply (div_le_iff₀ (mul_pos hn (by linarith))).mpr
    nlinarith

noncomputable def envelope (L : ℝ) (β : ℝ) (r : ℂ) : ℂ := ∑'n,term L β n r

theorem envelope_analytic_bound {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    AnalyticOnNhd ℂ (envelope L β) (domain (cutoff L β)) ∧
      ∀r∈domain (cutoff L β),‖envelope L β r‖≤(1-contraction L β (cutoff L β))⁻¹ := by
  have hc := contraction_control hL hβ
  have hc1 : contraction L β (cutoff L β)<1 := by linarith [hc.2]
  have hg := hasSum_geometric_of_lt_one hc.1 hc1
  have hd := term_control hL (cutoff_ge_one L β) hβ
  constructor
  · apply DifferentiableOn.analyticOnNhd _ (domain_open _)
    exact Complex.differentiableOn_tsum_of_summable_norm hg.summable
      (fun n=>(hd n).1.differentiableOn) (domain_open _) (fun n=>(hd n).2)
  · intro r hr
    exact tsum_of_norm_bounded hg (fun n=>(hd n).2 r hr)

end RWZ.NonLatticeCutPole.Far
