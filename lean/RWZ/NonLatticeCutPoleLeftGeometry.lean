import RWZ.NonLatticeCutPoleFarBounds
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Metric Complex
open NegativeRadialContinuation
open scoped Topology


noncomputable def anchor (L : ℝ) (β : ℝ) : ℝ := -Far.cutoff L β-1

noncomputable def point (L : ℝ) (β : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  (anchor L β:ℂ)+(StaticInfinityComplex.clamp t:ℂ)*(r-(anchor L β:ℂ))

theorem anchor_far (L : ℝ) (β : ℝ) :
    (anchor L β:ℂ)∈NegativeRadialJost.domain (Far.cutoff L β) := by
  change anchor L β< -Far.cutoff L β
  unfold anchor
  linarith

theorem anchor_negative (L : ℝ) (β : ℝ) : anchor L β<0 := by
  unfold anchor
  linarith [Far.cutoff_ge_one L β]

theorem point_mem (L : ℝ) (β : ℝ) {r : ℂ} (hr : r∈domain) (t : ℝ) : point L β r t∈domain := by
  have hc := StaticInfinityComplex.clamp_bounds t
  have ha := anchor_negative L β
  have he : (point L β r t).re=(1-StaticInfinityComplex.clamp t)*anchor L β+
      StaticInfinityComplex.clamp t*r.re := by simp [point];ring
  change r.re<0 at hr
  change (point L β r t).re<0
  rw [he]
  by_cases ht : StaticInfinityComplex.clamp t<1
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
      (mul_nonpos_of_nonneg_of_nonpos hc.1 hr.le)
  · have ht1 : StaticInfinityComplex.clamp t=1 := by linarith [hc.2]
    simp [ht1,hr]

noncomputable def radialGenerator (L : ℝ) (β : ℝ) (r : ℂ) : RadialState→L[ℂ]RadialState :=
  (r/(r-1)) • (radialFreeState+(((β:ℂ)/2)^2+complexRWPotential L r) • radialPotentialState)

noncomputable def generator (L : ℝ) (β : ℝ) (r : ℂ) (t : ℝ) : RadialState→L[ℂ]RadialState :=
  (r-(anchor L β:ℂ)) • radialGenerator L β (point L β r t)

theorem radial_generator_apply (L : ℝ) (β : ℝ) (r : ℂ) (v : RadialState) :
    radialGenerator L β r v=((r/(r-1))*v.2,
      (r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*v.1) := by
  simp [radialGenerator,radialFreeState,radialPotentialState]
  ring

theorem radial_generator_analytic (L : ℝ) (β : ℝ) :
    AnalyticOnNhd ℂ (radialGenerator L β) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  exact jacobian_analytic.differentiableOn.smul
    ((differentiableOn_const radialFreeState).add
      (((differentiableOn_const (((β:ℂ)/2)^2)).add (potential_analytic L).differentiableOn).smul
        (differentiableOn_const radialPotentialState)))

theorem generator_clamp (L : ℝ) (β : ℝ) (r : ℂ) (t : ℝ) :
    generator L β r (StaticInfinityComplex.clamp t)=generator L β r t := by
  simp [generator,point,StaticInfinityComplex.clamp_idempotent]

theorem point_joint_continuous (L : ℝ) (β : ℝ) :
    Continuous (fun q : ℂ×ℝ=>point L β q.1 q.2) := by
  unfold point
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp (StaticInfinityComplex.clamp_continuous.comp continuous_snd)).mul
      (continuous_fst.sub continuous_const))

theorem generator_joint_continuousOn (L : ℝ) (β : ℝ) :
    ContinuousOn (fun q : ℂ×ℝ=>generator L β q.1 q.2) (domain×ˢ(univ:Set ℝ)) := by
  have hm : MapsTo (fun q : ℂ×ℝ=>point L β q.1 q.2) (domain×ˢ(univ:Set ℝ)) domain :=
    fun q hq=>point_mem L β hq.1 q.2
  exact (continuous_fst.sub continuous_const).continuousOn.smul
    ((radial_generator_analytic L β).continuousOn.comp (point_joint_continuous L β).continuousOn hm)

theorem generator_continuous (L : ℝ) (β : ℝ) {r : ℂ} (hr : r∈domain) :
    Continuous (generator L β r) := by
  have hg : Continuous (fun t=>radialGenerator L β (point L β r t)) :=
    continuous_iff_continuousAt.mpr (fun t=>
      ((radial_generator_analytic L β _ (point_mem L β hr t)).continuousAt.comp
        ((point_joint_continuous L β).comp (continuous_const.prodMk continuous_id)).continuousAt))
  exact continuous_const.smul hg

theorem generator_parameter (L : ℝ) (β : ℝ) (t : ℝ) :
    DifferentiableOn ℂ (fun r=>generator L β r t) domain := by
  have hp : DifferentiableOn ℂ (fun r=>point L β r t) domain := by unfold point;fun_prop
  have hm : MapsTo (fun r=>point L β r t) domain domain := fun r hr=>point_mem L β hr t
  exact (differentiableOn_id.sub_const (anchor L β:ℂ)).smul
    ((radial_generator_analytic L β).differentiableOn.comp hp hm)

end RWZ.NonLatticeCutPole.Left
