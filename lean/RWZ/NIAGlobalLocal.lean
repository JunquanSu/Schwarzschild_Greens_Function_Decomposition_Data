import RWZ.NIAGlobalAS
import RWZ.NonLatticeCutPole
import RWZ.ActualFiniteSpectralContourKernel
import RWZ.NIAHighFrequencyRawIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace RWZ.NIAGlobal
open Set Filter Complex ExteriorJost MeasureTheory Metric
open scoped Topology

theorem actual_jump_extension (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (X Y : ℝ) :
    ∃G : ℂ→ℂ, AnalyticAt ℂ G (-(v:ℂ)) ∧
      G=ᶠ[𝓝[≠] (-(v:ℂ))] (fun s=>FrequencyContourMeromorphic.germGreen p ell hell 1 s X Y-
        FrequencyContourMeromorphic.germGreen p ell hell (-1) s X Y) := by
  by_cases he : v=darbouxGamma (multipoleL ell)
  · subst v
    exact ⟨asJump p ell X Y,actual_AS_jump_analytic p ell hell X Y,
      actual_AS_jump_extension p ell hell X Y⟩
  · obtain ⟨gp,hgp,hep⟩ := NonLatticeCutPole.actual_positive_nonAS_green_extension p ell hell hv he (Or.inl rfl) X Y
    obtain ⟨gm,hgm,hem⟩ := NonLatticeCutPole.actual_positive_nonAS_green_extension p ell hell hv he (Or.inr rfl) X Y
    exact ⟨fun s=>gp s-gm s,hgp.sub hgm,hep.sub hem⟩

theorem actual_germ_cut (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {v : ℝ} (hv : 0<v) (X Y : ℝ) :
    FrequencyContourMeromorphic.germGreen p ell hell σ (-(v:ℂ)) X Y=
      ContinuedUP.green p ell hell σ (-(v:ℂ)) X Y := by
  exact ActualFiniteSpectralContour.germ_ordinary_on_tilt p ell hell hσ (FrequencyContourMeromorphic.nia_tilt_domain hv σ)
    (by exact_mod_cast neg_ne_zero.mpr hv.ne') (by simp [damping,speed,Complex.mul_re]) X Y

theorem neg_ofReal_punctured (v : ℝ) :
    Tendsto (fun u : ℝ=>-(u:ℂ)) (𝓝[≠] v) (𝓝[≠] (-(v:ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.neg.tendsto v).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  change -(u:ℂ)≠-(v:ℂ)
  intro he
  exact hu (Complex.ofReal_inj.mp (neg_inj.mp he))

/-- A local analytic extension changes only a measure-zero center value.
This elementary helper never calls the raw center continuous. -/
theorem integrableAt_of_punctured_extension {f g : ℝ→ℂ} {v : ℝ}
    (hc : ∀ᶠu in 𝓝 v, ContinuousAt g u) (he : f=ᶠ[𝓝[≠] v] g) :
    IntegrableAtFilter f (𝓝 v) volume := by
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hc.and he')
  let K := Metric.closedBall v (r/2)
  have hK : ∀u∈K, ContinuousAt g u ∧ (u≠v→f u=g u) := by
    intro u hu
    exact hsub ((mem_ball).mpr (lt_of_le_of_lt hu (half_lt_self hr)))
  have hg : ContinuousOn g K := fun u hu=>(hK u hu).1.continuousWithinAt
  have hi : IntegrableOn g K volume := hg.integrableOn_compact (isCompact_closedBall v (r/2))
  refine ⟨K,Metric.closedBall_mem_nhds v (half_pos hr),hi.congr ?_⟩
  have hnot : ∀ᵐu : ℝ ∂volume,u≠v := by
    simpa using (Set.countable_singleton v).ae_not_mem volume
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae hnot] with u hu hn
  exact ((hK u hu).2 hn).symm

/-- Literal raw, normalized time-cut density is locally integrable at
EVERY positive finite frequency, including AS and the lattice. -/
theorem actual_raw_locally_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    LocallyIntegrableOn (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) (Ioi 0) volume := by
  intro v hv
  obtain ⟨G,hG,hE⟩ := actual_jump_extension p ell hell hv X Y
  let H : ℝ→ℂ := fun u=>(Real.exp (-u*T):ℂ)*(G (-(u:ℂ))/(2*(Real.pi:ℂ)*I))
  have hC : ∀ᶠu in 𝓝 v,ContinuousAt H u := by
    have he := (Complex.continuous_ofReal.neg.tendsto v).eventually hG.eventually_analyticAt
    filter_upwards [he] with u hu
    have hcomp : ContinuousAt (fun w : ℝ=>G (-(w:ℂ))) u :=
      hu.continuousAt.comp (f:=fun w : ℝ=>-(w:ℂ)) (show ContinuousAt (fun w : ℝ=>-(w:ℂ)) u by fun_prop)
    exact (by fun_prop : ContinuousAt (fun w : ℝ=>(Real.exp (-w*T):ℂ)) u).mul (hcomp.div_const _)
  have hEq : (NIAHighFrequency.rawTimeDensity p ell hell · X Y T)=ᶠ[𝓝[≠] v] H := by
    filter_upwards [hE.comp_tendsto (neg_ofReal_punctured v),
      nhdsWithin_le_nhds (eventually_gt_nhds hv)] with u he hu
    unfold NIAHighFrequency.rawTimeDensity niaGreenJump
    dsimp [H]
    dsimp only [Function.comp_def] at he
    rw [he,actual_germ_cut p ell hell (Or.inl rfl) hu X Y,
      actual_germ_cut p ell hell (Or.inr rfl) hu X Y]
  exact (integrableAt_of_punctured_extension hC hEq).filter_mono nhdsWithin_le_nhds

end RWZ.NIAGlobal
