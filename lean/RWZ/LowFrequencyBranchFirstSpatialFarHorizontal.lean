import RWZ.LowFrequencyBranchFirstSpatialFarIdentity

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

noncomputable def horizontal (Z : ℂ) (c t : ℝ) : ℂ := Z+(((1-t)*c:ℝ):ℂ)

theorem horizontal_geometry {Z : ℂ} (hZ : 0<Z.re) {c t : ℝ} (hc : 0≤c) (ht : t≤1) :
    0<(horizontal Z c t).re ∧ ‖Z‖≤‖horizontal Z c t‖ := by
  have hd : 0≤(1-t)*c := mul_nonneg (by linarith) hc
  have hre : (horizontal Z c t).re=Z.re+(1-t)*c := by simp [horizontal]
  have him : (horizontal Z c t).im=Z.im := by simp [horizontal]
  refine ⟨by rw [hre];linarith,?_⟩
  have hs : ‖Z‖^2≤‖horizontal Z c t‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,hre,him]
    nlinarith [mul_nonneg hZ.le hd]
  nlinarith [norm_nonneg Z,norm_nonneg (horizontal Z c t)]

theorem horizontal_hasDeriv (Z : ℂ) (c t : ℝ) :
    HasDerivAt (horizontal Z c) (-(c:ℂ)) t := by
  convert (((hasDerivAt_id t).const_sub 1).mul_const c).ofReal_comp.const_add Z using 1
  simp

/-- Genuine finite ODE transport identifies the series on the whole
spatial RHP outside a disk. The path moves left from an already
identified right endpoint and never crosses the excluded disk. -/
theorem actual_canonical_whole_exterior (ell : ℕ) (hell : 2≤ell) :
    ∃ R : ℝ,0<R ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      value ell Z=StaticInfinityComplex.value ell Z ∧
        first ell Z=StaticInfinityComplex.first ell Z := by
  obtain ⟨R,hR,hgeom⟩ := actual_spatial_far_threshold ell
  obtain ⟨C,_hC,hid⟩ := actual_canonical_right_tail ell hell
  refine ⟨R,hR,fun Z hZ hnorm => ?_⟩
  let c : ℝ := max (C-Z.re+1) 1
  have hc : 0<c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hstart : C<(horizontal Z c 0).re := by
    simp only [horizontal,sub_zero,one_mul,Complex.add_re,Complex.ofReal_re]
    dsimp [c]
    linarith [le_max_left (C-Z.re+1) 1]
  have hD (t : ℝ) (ht : t∈Icc 0 1) : horizontal Z c t∈domain ell :=
    (hgeom _ (horizontal_geometry hZ hc.le ht.2).1
      (hnorm.trans (horizontal_geometry hZ hc.le ht.2).2)).1
  let w : ℝ→ℂ := fun t => -(c:ℂ)*(exteriorPotential .axial ell
    (horizontal Z c (StaticInfinityComplex.clamp t))-1)
  have hpc : Continuous (fun t : ℝ => horizontal Z c (StaticInfinityComplex.clamp t)) := by
    unfold horizontal
    exact continuous_const.add (Complex.continuous_ofReal.comp
      ((continuous_const.sub StaticInfinityComplex.clamp_continuous).mul continuous_const))
  have hw : Continuous w := by
    apply continuous_const.mul
    apply Continuous.sub _ continuous_const
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((exterior_potential_analytic .axial ell hell _ (Or.inl
      (horizontal_geometry hZ hc.le (StaticInfinityComplex.clamp_bounds t).2).1)).continuousAt.comp (f:=fun u : ℝ => horizontal Z c (StaticInfinityComplex.clamp u))
        hpc.continuousAt)
  let q : ℝ→ℂ := fun t => value ell (horizontal Z c t)
  let p : ℝ→ℂ := fun t => first ell (horizontal Z c t)
  let f : ℝ→ℂ := fun t => StaticInfinityComplex.value ell (horizontal Z c t)
  let g : ℝ→ℂ := fun t => StaticInfinityComplex.first ell (horizontal Z c t)
  have hq (t : ℝ) (ht : t∈Icc 0 1) : HasDerivAt q (-(c:ℂ)*p t) t := by
    convert (actual_value_hasDeriv ell hell (hD t ht)).scomp t (horizontal_hasDeriv Z c t) using 1
  have hp (t : ℝ) (ht : t∈Icc 0 1) : HasDerivAt p (-(c:ℂ)*q t+w t*q t) t := by
    convert (actual_first_hasDeriv ell hell (hD t ht)).scomp t (horizontal_hasDeriv Z c t) using 1
    dsimp [q,w]
    rw [StaticInfinityComplex.clamp_of_mem ht]
    ring
  have hf (t : ℝ) (ht : t∈Icc 0 1) : HasDerivAt f (-(c:ℂ)*g t) t := by
    convert (StaticInfinityComplex.value_hasDeriv ell hell (hD t ht).1).scomp t
      (horizontal_hasDeriv Z c t) using 1
  have hg (t : ℝ) (ht : t∈Icc 0 1) : HasDerivAt g (-(c:ℂ)*f t+w t*f t) t := by
    convert (StaticInfinityComplex.first_hasDeriv ell hell (hD t ht).1).scomp t
      (horizontal_hasDeriv Z c t) using 1
    dsimp [f,w]
    rw [StaticInfinityComplex.clamp_of_mem ht]
    ring
  have hi : q 0=f 0 ∧ p 0=g 0 := hid _ hstart
  have he := ExteriorMatchingEndpoint.interval_state_unique (-(c:ℂ)) hw
    (by norm_num : (0:ℝ)≤1) hq hp hf hg hi
  simpa only [q,p,f,g,horizontal,sub_self,zero_mul,Complex.ofReal_zero,add_zero] using he

end RWZ.LowFrequencyBranchFirst.SpatialFar
