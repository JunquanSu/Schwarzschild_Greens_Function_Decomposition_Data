import RWZ.NegativeRadialJost
import RWZ.StaticInfinityComplexGeometry

namespace RWZ.NegativeRadialContinuation
open Set Filter Metric Complex
open scoped Topology

def domain : Set ℂ := {r | r.re<0}

noncomputable def anchor (L : ℝ) (N : ℕ) : ℝ := -NegativeRadialJost.cutoff L N-1

noncomputable def point (L : ℝ) (N : ℕ) (r : ℂ) (t : ℝ) : ℂ :=
  (anchor L N:ℂ)+(StaticInfinityComplex.clamp t:ℂ)*(r-(anchor L N:ℂ))

theorem anchor_far (L : ℝ) (N : ℕ) :
    (anchor L N:ℂ)∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N) := by
  change anchor L N< -NegativeRadialJost.cutoff L N
  unfold anchor
  linarith

theorem anchor_negative (L : ℝ) (N : ℕ) : anchor L N<0 := by
  unfold anchor
  linarith [NegativeRadialJost.cutoff_ge_one L N]

theorem domain_open : IsOpen domain := isOpen_lt Complex.continuous_re continuous_const

theorem radial_nonzero {r : ℂ} (hr : r∈domain) : r≠0 := by
  intro h
  have : r.re<0 := hr
  simp [h] at this

theorem shifted_nonzero {r : ℂ} (hr : r∈domain) : r-1≠0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [sub_re,one_re,zero_re] at h'
  have : r.re<0 := hr
  linarith

theorem point_mem (L : ℝ) (N : ℕ) {r : ℂ} (hr : r∈domain) (t : ℝ) : point L N r t∈domain := by
  have hc := StaticInfinityComplex.clamp_bounds t
  have ha := anchor_negative L N
  have he : (point L N r t).re=(1-StaticInfinityComplex.clamp t)*anchor L N+
      StaticInfinityComplex.clamp t*r.re := by simp [point];ring
  change r.re<0 at hr
  change (point L N r t).re<0
  rw [he]
  by_cases ht : StaticInfinityComplex.clamp t<1
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
      (mul_nonpos_of_nonneg_of_nonpos hc.1 hr.le)
  · have ht1 : StaticInfinityComplex.clamp t=1 := by linarith [hc.2]
    simp [ht1,hr]

theorem potential_analytic (L : ℝ) : AnalyticOnNhd ℂ (complexRWPotential L) domain := by
  intro r hr
  unfold complexRWPotential
  exact ((analyticAt_id.sub analyticAt_const).mul
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).div
      (analyticAt_id.pow 4) (pow_ne_zero 4 (radial_nonzero hr))

theorem jacobian_analytic : AnalyticOnNhd ℂ (fun r : ℂ=>r/(r-1)) domain := by
  intro r hr
  exact analyticAt_id.div (analyticAt_id.sub analyticAt_const) (shifted_nonzero hr)

noncomputable def radialGenerator (L : ℝ) (N : ℕ) (r : ℂ) : RadialState→L[ℂ]RadialState :=
  (r/(r-1)) • (radialFreeState+(((N:ℂ)/2)^2+complexRWPotential L r) • radialPotentialState)

noncomputable def generator (L : ℝ) (N : ℕ) (r : ℂ) (t : ℝ) : RadialState→L[ℂ]RadialState :=
  (r-(anchor L N:ℂ)) • radialGenerator L N (point L N r t)

theorem radial_generator_apply (L : ℝ) (N : ℕ) (r : ℂ) (v : RadialState) :
    radialGenerator L N r v=((r/(r-1))*v.2,
      (r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*v.1) := by
  simp [radialGenerator,radialFreeState,radialPotentialState]
  ring

theorem radial_generator_analytic (L : ℝ) (N : ℕ) :
    AnalyticOnNhd ℂ (radialGenerator L N) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  exact jacobian_analytic.differentiableOn.smul
    ((differentiableOn_const radialFreeState).add
      (((differentiableOn_const (((N:ℂ)/2)^2)).add (potential_analytic L).differentiableOn).smul
        (differentiableOn_const radialPotentialState)))

theorem generator_clamp (L : ℝ) (N : ℕ) (r : ℂ) (t : ℝ) :
    generator L N r (StaticInfinityComplex.clamp t)=generator L N r t := by
  simp [generator,point,StaticInfinityComplex.clamp_idempotent]

theorem point_joint_continuous (L : ℝ) (N : ℕ) :
    Continuous (fun q : ℂ×ℝ=>point L N q.1 q.2) := by
  unfold point
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp (StaticInfinityComplex.clamp_continuous.comp continuous_snd)).mul
      (continuous_fst.sub continuous_const))

theorem generator_joint_continuousOn (L : ℝ) (N : ℕ) :
    ContinuousOn (fun q : ℂ×ℝ=>generator L N q.1 q.2) (domain×ˢ(univ:Set ℝ)) := by
  have hm : MapsTo (fun q : ℂ×ℝ=>point L N q.1 q.2) (domain×ˢ(univ:Set ℝ)) domain :=
    fun q hq=>point_mem L N hq.1 q.2
  exact (continuous_fst.sub continuous_const).continuousOn.smul
    ((radial_generator_analytic L N).continuousOn.comp (point_joint_continuous L N).continuousOn hm)

theorem generator_continuous (L : ℝ) (N : ℕ) {r : ℂ} (hr : r∈domain) :
    Continuous (generator L N r) := by
  have hg : Continuous (fun t=>radialGenerator L N (point L N r t)) :=
    continuous_iff_continuousAt.mpr (fun t=>
      ((radial_generator_analytic L N _ (point_mem L N hr t)).continuousAt.comp
        ((point_joint_continuous L N).comp (continuous_const.prodMk continuous_id)).continuousAt))
  exact continuous_const.smul hg

theorem generator_parameter (L : ℝ) (N : ℕ) (t : ℝ) :
    DifferentiableOn ℂ (fun r=>generator L N r t) domain := by
  have hp : DifferentiableOn ℂ (fun r=>point L N r t) domain := by unfold point;fun_prop
  have hm : MapsTo (fun r=>point L N r t) domain domain := fun r hr=>point_mem L N hr t
  exact (differentiableOn_id.sub_const (anchor L N:ℂ)).smul
    ((radial_generator_analytic L N).differentiableOn.comp hp hm)

end RWZ.NegativeRadialContinuation
