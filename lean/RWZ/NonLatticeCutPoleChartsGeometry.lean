import RWZ.NonLatticeCutPoleBankIdentification
import RWZ.NegativeRadialCharts

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric Complex
open NegativeRadialCharts
open scoped Topology

noncomputable def generator (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) (t : ℝ) : RadialState→L[ℂ]RadialState :=
  (r-anchor upper) • Left.radialGenerator L β (point upper r t)

theorem radial_generator_analytic (L : ℝ) (β : ℝ) (upper : Bool) :
    AnalyticOnNhd ℂ (Left.radialGenerator L β) (domain upper) := by
  have hj : AnalyticOnNhd ℂ (fun r : ℂ=>r/(r-1)) (domain upper) :=
    fun r hr=>analyticAt_id.div (analyticAt_id.sub analyticAt_const) (shifted_nonzero hr)
  unfold Left.radialGenerator
  apply DifferentiableOn.analyticOnNhd _ (domain_open upper)
  exact hj.differentiableOn.smul
    ((differentiableOn_const radialFreeState).add
      (((differentiableOn_const (((β:ℂ)/2)^2)).add (potential_analytic L upper).differentiableOn).smul
        (differentiableOn_const radialPotentialState)))

theorem generator_clamp (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) (t : ℝ) :
    generator L β upper r (StaticInfinityComplex.clamp t)=generator L β upper r t := by
  simp [generator,point,StaticInfinityComplex.clamp_idempotent]

theorem generator_joint_continuousOn (L : ℝ) (β : ℝ) (upper : Bool) :
    ContinuousOn (fun q : ℂ×ℝ=>generator L β upper q.1 q.2) ((domain upper)×ˢ(univ:Set ℝ)) := by
  have hm : MapsTo (fun q : ℂ×ℝ=>point upper q.1 q.2) ((domain upper)×ˢ(univ:Set ℝ)) (domain upper) :=
    fun q hq=>point_mem upper hq.1 q.2
  exact (continuous_fst.sub continuous_const).continuousOn.smul
    ((radial_generator_analytic L β upper).continuousOn.comp (point_joint_continuous upper).continuousOn hm)

theorem generator_continuous (L : ℝ) (β : ℝ) {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    Continuous (generator L β upper r) := by
  have hg : Continuous (fun t=>Left.radialGenerator L β (point upper r t)) :=
    continuous_iff_continuousAt.mpr (fun t=>
      ((radial_generator_analytic L β upper _ (point_mem upper hr t)).continuousAt.comp
        ((point_joint_continuous upper).comp (continuous_const.prodMk continuous_id)).continuousAt))
  exact continuous_const.smul hg

theorem generator_parameter (L : ℝ) (β : ℝ) (upper : Bool) (t : ℝ) :
    DifferentiableOn ℂ (fun r=>generator L β upper r t) (domain upper) := by
  have hp : DifferentiableOn ℂ (fun r=>point upper r t) (domain upper) := by unfold point;fun_prop
  have hm : MapsTo (fun r=>point upper r t) (domain upper) (domain upper) := fun r hr=>point_mem upper hr t
  exact (differentiableOn_id.sub_const (anchor upper)).smul
    ((radial_generator_analytic L β upper).differentiableOn.comp hp hm)

end RWZ.NonLatticeCutPole.Charts
