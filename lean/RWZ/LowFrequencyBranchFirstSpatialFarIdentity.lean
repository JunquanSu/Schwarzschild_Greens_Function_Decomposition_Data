import RWZ.LowFrequencyBranchFirstSpatialFarGeometry

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter Metric
open scoped Topology

theorem actual_canonical_right_tail (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℂ, C < Z.re →
      value ell Z=StaticInfinityComplex.value ell Z ∧
        first ell Z=StaticInfinityComplex.first ell Z := by
  obtain ⟨a,ha,har⟩ := actual_canonical_real_tail ell hell
  obtain ⟨R,hR,hgeom⟩ := actual_spatial_far_threshold ell
  let C := max a R+1
  have hC : 0<C := by dsimp [C];linarith [le_max_left a R]
  let S := {Z : ℂ | C<Z.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hdom (Z : ℂ) (hZ : Z∈S) : Z∈domain ell := by
    apply (hgeom Z (hC.trans hZ) _).1
    have hh := Complex.re_le_norm Z
    dsimp [C,S] at hZ
    linarith [le_max_right a R]
  have hf : AnalyticOnNhd ℂ (value ell) S := fun Z hZ => actual_value_analytic ell hell (hdom Z hZ)
  have hg : AnalyticOnNhd ℂ (StaticInfinityComplex.value ell) S :=
    fun Z hZ => StaticInfinityComplex.value_analytic ell hell Z (hC.trans hZ)
  let z0 : ℂ := ((C+1:ℝ):ℂ)
  have hz0 : z0∈S := by change C<C+1;linarith
  have he : EqOn (value ell) (StaticInfinityComplex.value ell) S := by
    apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_halfSpace_re_gt C).isPreconnected hz0
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := C+1+ε/2
    have hx : C<x := by dsimp [x];linarith
    have hax : a<x := by dsimp [C] at hx;linarith [le_max_left a R]
    have hxp : 0<x := hC.trans hx
    refine ⟨(x:ℂ),⟨?_,?_⟩,?_⟩
    · exact (har x hax).1.trans (StaticInfinityComplex.actual_real_rows ell hell hxp).1.symm
    · simp only [mem_singleton_iff]
      intro hh
      have hh' := congrArg Complex.re hh
      dsimp [z0,x] at hh'
      linarith
    · have hh : z0-(x:ℂ)=((-ε/2:ℝ):ℂ) := by dsimp [z0,x];push_cast;ring
      rw [dist_eq_norm,hh,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -ε/2<0)]
      linarith
  refine ⟨C,hC,fun Z hZ => ⟨he hZ,?_⟩⟩
  have hd := (actual_value_hasDeriv ell hell (hdom Z hZ)).congr_of_eventuallyEq
    (show StaticInfinityComplex.value ell =ᶠ[𝓝 Z] value ell from by
      filter_upwards [hS.mem_nhds hZ] with W hW
      exact (he hW).symm)
  exact hd.unique (StaticInfinityComplex.value_hasDeriv ell hell (hC.trans hZ))

end RWZ.LowFrequencyBranchFirst.SpatialFar
