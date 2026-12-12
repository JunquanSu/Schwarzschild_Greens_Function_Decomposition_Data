import RWZ.LowFrequencyBranchFirstSpatialFarUnique

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

/-- Both ordinary rows of the infinity series are identified with the
SAME constructed canonical staticUP on a derived real tail. Desired
normalization, ODE, boundary data and uniqueness are not caller premises. -/
theorem actual_canonical_real_tail (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, a < x →
      value ell (x:ℂ)=(staticInfinityMode .axial ell x:ℂ) ∧
        first ell (x:ℂ)=((deriv (staticInfinityMode .axial ell) x:ℝ):ℂ) := by
  let f := fun x : ℝ => (staticInfinityMode .axial ell x:ℂ)
  let fp := fun x : ℝ => ((deriv (staticInfinityMode .axial ell) x:ℝ):ℂ)
  let g := fun x : ℝ => value ell (x:ℂ)
  let gp := fun x : ℝ => first ell (x:ℂ)
  have hunit := actual_real_unit_limit ell hell
  have hne : ∀ᶠ x : ℝ in atTop, g x ≠ 0 := by
    filter_upwards [hunit.eventually_ne (by norm_num : (1:ℂ)≠0)] with x hx
    exact fun he => hx (by simp only [g] at he;rw [he,mul_zero])
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((actual_real_domain_eventually ell).and hne)
  let b := max a 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  have hdom (x : ℝ) (hx : x ∈ Ioi b) : (x:ℂ) ∈ domain ell :=
    (ha x ((le_max_left a 1).trans hx.le)).1
  have hn (x : ℝ) (hx : x ∈ Ioi b) : g x ≠ 0 :=
    (ha x ((le_max_left a 1).trans hx.le)).2
  have hff (x : ℝ) (_hx : x ∈ Ioi b) : HasDerivAt f (fp x) x :=
    ((static_infinity_actual_mode_derivative .axial ell hell x).differentiableAt.hasDerivAt).ofReal_comp
  have hfp (x : ℝ) (_hx : x ∈ Ioi b) : HasDerivAt fp ((physicalPotential .axial ell x:ℂ)*f x) x := by
    simpa only [Complex.ofReal_mul] using (static_infinity_actual_mode_ode .axial ell hell x).ofReal_comp
  have hgg (x : ℝ) (hx : x ∈ Ioi b) : HasDerivAt g (gp x) x :=
    (actual_value_hasDeriv ell hell (hdom x hx)).comp_ofReal
  have hgp (x : ℝ) (hx : x ∈ Ioi b) : HasDerivAt gp ((physicalPotential .axial ell x:ℂ)*g x) x := by
    have hd := (actual_first_hasDeriv ell hell (hdom x hx)).comp_ofReal
    rw [exterior_potential_real .axial ell hell x (hb.trans hx)] at hd
    exact hd
  have hu : Tendsto f atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (static_infinity_actual_mode_decay .axial ell hell)
  have hup : Tendsto fp atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (static_infinity_actual_mode_derivative_decay .axial ell hell)
  have hfu : Tendsto (fun x : ℝ => (exteriorRho x:ℂ)^ell*f x) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (static_infinity_actual_mode_normalized .axial ell hell)
  have hratio : Tendsto (fun x => f x/g x) atTop (𝓝 1) := by
    have hh := hfu.div hunit (one_ne_zero : (1:ℂ) ≠ 0)
    simp only [div_one] at hh
    apply hh.congr'
    exact Eventually.of_forall (fun x => by
      have hr : (exteriorRho x:ℂ)^ell ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one x))))
      dsimp only
      exact mul_div_mul_left (f x) (g x) hr)
  have he := decaying_tail_unique hff hfp hgg hgp hu hup
    (actual_real_value_decay ell hell) (actual_real_first_decay ell hell) hn hratio
  refine ⟨b,hb,fun x hx => ?_⟩
  exact ⟨(he x hx).1.symm,(he x hx).2.symm⟩

end RWZ.LowFrequencyBranchFirst.SpatialFar
