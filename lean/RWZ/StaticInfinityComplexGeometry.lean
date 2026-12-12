import RWZ.StaticInfinity
import RWZ.ExteriorInversePotential
import RWZ.PhysicalFrobeniusPropagationFlow
import RWZ.ExteriorCollarIntegral

namespace RWZ.StaticInfinityComplex
open Set Filter Metric Complex
open scoped Topology

def domain : Set ℂ := {Z | 0<Z.re}

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)

noncomputable def point (Z : ℂ) (t : ℝ) : ℂ :=
  1+(clamp t:ℂ)*(Z-1)

theorem domain_open : IsOpen domain := isOpen_lt continuous_const Complex.continuous_re

theorem clamp_bounds (t : ℝ) : 0≤clamp t ∧ clamp t≤1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_of_mem {t : ℝ} (ht : t∈Icc 0 1) : clamp t=t := by
  simp only [clamp,min_eq_left ht.2,max_eq_right ht.1]

theorem clamp_idempotent (t : ℝ) : clamp (clamp t)=clamp t := clamp_of_mem (clamp_bounds t)

theorem clamp_continuous : Continuous clamp := by unfold clamp;fun_prop

theorem point_mem {Z : ℂ} (hZ : Z∈domain) (t : ℝ) : point Z t∈domain := by
  change 0<(point Z t).re
  have hc := clamp_bounds t
  change 0<Z.re at hZ
  have he : (point Z t).re=(1-clamp t)+clamp t*Z.re := by simp [point];ring
  rw [he]
  by_cases hz : Z.re≤1
  · have hm : 0≤(1-clamp t)*(1-Z.re) := mul_nonneg (by linarith [hc.2]) (by linarith)
    nlinarith
  · have hm : 0≤clamp t*(Z.re-1) := mul_nonneg hc.1 (by linarith)
    linarith

noncomputable def generator (ell : ℕ) (Z : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  (Z-1) • (radialFreeState+exteriorPotential .axial ell (point Z t) • radialPotentialState)

theorem generator_apply (ell : ℕ) (Z : ℂ) (t : ℝ) (v : RadialState) :
    generator ell Z t v=((Z-1)*v.2,(Z-1)*exteriorPotential .axial ell (point Z t)*v.1) := by
  simp [generator,radialFreeState,radialPotentialState]
  ring

theorem generator_clamp (ell : ℕ) (Z : ℂ) (t : ℝ) :
    generator ell Z (clamp t)=generator ell Z t := by simp [generator,point,clamp_idempotent]

theorem point_joint_continuous : Continuous (fun q : ℂ×ℝ => point q.1 q.2) := by
  unfold point
  exact continuous_const.add ((Complex.continuous_ofReal.comp (clamp_continuous.comp continuous_snd)).mul
    (continuous_fst.sub continuous_const))

theorem generator_joint_continuousOn (ell : ℕ) (hell : 2≤ell) :
    ContinuousOn (fun q : ℂ×ℝ => generator ell q.1 q.2) (domain×ˢ(univ:Set ℝ)) := by
  have hm : MapsTo (fun q : ℂ×ℝ => point q.1 q.2) (domain×ˢ(univ:Set ℝ)) exteriorAnalyticDomain :=
    fun q hq => Or.inl (point_mem hq.1 q.2)
  have hq := (exterior_potential_analytic .axial ell hell).continuousOn.comp
    point_joint_continuous.continuousOn hm
  exact (continuous_fst.sub continuous_const).continuousOn.smul
    (continuous_const.continuousOn.add (hq.smul continuous_const.continuousOn))

theorem generator_continuous (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    Continuous (generator ell Z) := by
  have hq : Continuous (fun t => exteriorPotential .axial ell (point Z t)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      ((exterior_potential_analytic .axial ell hell _ (Or.inl (point_mem hZ t))).continuousAt.comp
        ((point_joint_continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)))
  exact continuous_const.smul (continuous_const.add (hq.smul continuous_const))

theorem generator_parameter (ell : ℕ) (hell : 2≤ell) (t : ℝ) :
    DifferentiableOn ℂ (fun Z => generator ell Z t) domain := by
  have hp : DifferentiableOn ℂ (fun Z => point Z t) domain := by unfold point;fun_prop
  have hm : MapsTo (fun Z => point Z t) domain exteriorAnalyticDomain := fun Z hZ => Or.inl (point_mem hZ t)
  have hq := (exterior_potential_analytic .axial ell hell).differentiableOn.comp hp hm
  exact (differentiableOn_id.sub_const 1).smul
    ((differentiableOn_const radialFreeState).add (hq.smul (differentiableOn_const radialPotentialState)))

end RWZ.StaticInfinityComplex
