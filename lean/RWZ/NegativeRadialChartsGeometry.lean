import RWZ.NegativeRadialContinuation

namespace RWZ.NegativeRadialCharts
open Set Filter Metric Complex
open scoped Topology

def domain (upper : Bool) : Set ℂ := if upper then {r | 0<r.im} else {r | r.im<0}
noncomputable def anchor (upper : Bool) : ℂ := if upper then -1+Complex.I else -1-Complex.I
noncomputable def point (upper : Bool) (r : ℂ) (t : ℝ) : ℂ :=
  anchor upper+(StaticInfinityComplex.clamp t:ℂ)*(r-anchor upper)

noncomputable def generator (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) (t : ℝ) : RadialState→L[ℂ]RadialState :=
  (r-anchor upper) • NegativeRadialContinuation.radialGenerator L N (point upper r t)

theorem domain_open (upper : Bool) : IsOpen (domain upper) := by
  cases upper <;> simp only [domain,Bool.false_eq_true,if_false,if_true]
  · exact isOpen_lt Complex.continuous_im continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_im

theorem domain_convex (upper : Bool) : Convex ℝ (domain upper) := by
  cases upper <;> simp only [domain,Bool.false_eq_true,if_false,if_true]
  · exact convex_halfSpace_im_lt 0
  · exact convex_halfSpace_im_gt 0

theorem anchor_mem (upper : Bool) : anchor upper∈domain upper := by
  cases upper <;> norm_num [anchor,domain]

theorem anchor_left (upper : Bool) : (anchor upper).re<0 := by
  cases upper <;> norm_num [anchor]

theorem radial_nonzero {upper : Bool} {r : ℂ} (hr : r∈domain upper) : r≠0 := by
  intro h
  subst r
  cases upper <;> simp [domain] at hr

theorem shifted_nonzero {upper : Bool} {r : ℂ} (hr : r∈domain upper) : r-1≠0 := by
  intro h
  have he : r=1 := sub_eq_zero.mp h
  subst r
  cases upper <;> simp [domain] at hr

theorem point_mem (upper : Bool) {r : ℂ} (hr : r∈domain upper) (t : ℝ) : point upper r t∈domain upper := by
  let c := StaticInfinityComplex.clamp t
  have hc := StaticInfinityComplex.clamp_bounds t
  have he : point upper r t=(1-c) • anchor upper+c • r := by
    simp only [point,Complex.real_smul]
    dsimp [c]
    push_cast
    ring
  rw [he]
  exact domain_convex upper (anchor_mem upper) hr (sub_nonneg.mpr hc.2) hc.1 (by ring)

theorem potential_analytic (L : ℝ) (upper : Bool) : AnalyticOnNhd ℂ (complexRWPotential L) (domain upper) := by
  intro r hr
  unfold complexRWPotential
  exact ((analyticAt_id.sub analyticAt_const).mul
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).div
      (analyticAt_id.pow 4) (pow_ne_zero 4 (radial_nonzero hr))

theorem radial_generator_analytic (L : ℝ) (N : ℕ) (upper : Bool) :
    AnalyticOnNhd ℂ (NegativeRadialContinuation.radialGenerator L N) (domain upper) := by
  have hj : AnalyticOnNhd ℂ (fun r : ℂ=>r/(r-1)) (domain upper) :=
    fun r hr=>analyticAt_id.div (analyticAt_id.sub analyticAt_const) (shifted_nonzero hr)
  unfold NegativeRadialContinuation.radialGenerator
  apply DifferentiableOn.analyticOnNhd _ (domain_open upper)
  exact hj.differentiableOn.smul
    ((differentiableOn_const radialFreeState).add
      (((differentiableOn_const (((N:ℂ)/2)^2)).add (potential_analytic L upper).differentiableOn).smul
        (differentiableOn_const radialPotentialState)))

theorem generator_clamp (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) (t : ℝ) :
    generator L N upper r (StaticInfinityComplex.clamp t)=generator L N upper r t := by
  simp [generator,point,StaticInfinityComplex.clamp_idempotent]

theorem point_joint_continuous (upper : Bool) :
    Continuous (fun q : ℂ×ℝ=>point upper q.1 q.2) := by
  unfold point
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp (StaticInfinityComplex.clamp_continuous.comp continuous_snd)).mul
      (continuous_fst.sub continuous_const))

theorem generator_joint_continuousOn (L : ℝ) (N : ℕ) (upper : Bool) :
    ContinuousOn (fun q : ℂ×ℝ=>generator L N upper q.1 q.2) ((domain upper)×ˢ(univ:Set ℝ)) := by
  have hm : MapsTo (fun q : ℂ×ℝ=>point upper q.1 q.2) ((domain upper)×ˢ(univ:Set ℝ)) (domain upper) :=
    fun q hq=>point_mem upper hq.1 q.2
  exact (continuous_fst.sub continuous_const).continuousOn.smul
    ((radial_generator_analytic L N upper).continuousOn.comp (point_joint_continuous upper).continuousOn hm)

theorem generator_continuous (L : ℝ) (N : ℕ) {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    Continuous (generator L N upper r) := by
  have hg : Continuous (fun t=>NegativeRadialContinuation.radialGenerator L N (point upper r t)) :=
    continuous_iff_continuousAt.mpr (fun t=>
      ((radial_generator_analytic L N upper _ (point_mem upper hr t)).continuousAt.comp
        ((point_joint_continuous upper).comp (continuous_const.prodMk continuous_id)).continuousAt))
  exact continuous_const.smul hg

theorem generator_parameter (L : ℝ) (N : ℕ) (upper : Bool) (t : ℝ) :
    DifferentiableOn ℂ (fun r=>generator L N upper r t) (domain upper) := by
  have hp : DifferentiableOn ℂ (fun r=>point upper r t) (domain upper) := by unfold point;fun_prop
  have hm : MapsTo (fun r=>point upper r t) (domain upper) (domain upper) := fun r hr=>point_mem upper hr t
  exact (differentiableOn_id.sub_const (anchor upper)).smul
    ((radial_generator_analytic L N upper).differentiableOn.comp hp hm)

end RWZ.NegativeRadialCharts
