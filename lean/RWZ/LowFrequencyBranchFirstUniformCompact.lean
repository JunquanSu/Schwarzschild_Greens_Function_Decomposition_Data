import RWZ.LowFrequencyBranchFirstSeedGrowth

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter
open scoped Topology

/-- Compact completion used below for the actual weighted primitive
tails and actual anchor coefficient functions on one physical ray. -/
theorem continuous_tail_bound {f : ℝ→ℂ} (hf : Continuous f) {D : ℝ}
    (he : ∀ᶠ u : ℝ in atTop,‖f u‖≤D) :
    ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ‖f u‖≤C := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  let T := max U 0
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).bddAbove_image hf.norm.continuousOn
  refine ⟨max (max B D) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun u hu => ?_⟩
  by_cases hut : u≤T
  · exact (hB ⟨u,⟨hu,hut⟩,rfl⟩).trans ((le_max_left B D).trans (le_max_left _ _))
  · exact (hU u ((le_max_left U 0).trans (le_of_not_ge hut))).trans
      ((le_max_right B D).trans (le_max_left _ _))

theorem actual_ray_norm_weight {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1)
    {u : ℝ} (hu : 0≤u) :
    1+u≤(1+1/A)*‖exteriorRayPoint A 0 σ u‖ ∧ u≤‖exteriorRayPoint A 0 σ u‖ := by
  have hre : A≤‖exteriorRayPoint A 0 σ u‖ := by
    have h := Complex.abs_re_le_norm (exteriorRayPoint A 0 σ u)
    simpa only [exterior_ray_re,zero_mul,add_zero,abs_of_pos hA] using h
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp only [exterior_ray_im,one_mul,neg_one_mul,abs_neg,abs_of_nonneg hu]
  have huZ : u≤‖exteriorRayPoint A 0 σ u‖ := by
    simpa only [him] using Complex.abs_im_le_norm (exteriorRayPoint A 0 σ u)
  refine ⟨?_,huZ⟩
  have hdiv : 1≤‖exteriorRayPoint A 0 σ u‖/A := (le_div_iff₀ hA).mpr (by simpa using hre)
  calc
    _ ≤ ‖exteriorRayPoint A 0 σ u‖/A+‖exteriorRayPoint A 0 σ u‖ := add_le_add hdiv huZ
    _ = _ := by ring

theorem weighted_power_cancel (a b : ℝ) (p : ℕ) (hb : 0<b) :
    b^p*(a/b^p)=a := by
  rw [←mul_div_assoc,mul_comm (b^p) a,mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')]

/-- Actual physical ray restriction of a proved whole-RHP decaying
primitive. Its finite part is controlled by continuity, not by an
unjustified extension of an exterior estimate to a compact interval. -/
theorem actual_ray_primitive_decay (p : ℕ) {F : ℂ→ℂ} {K : ℂ}
    (hF : ContinuousOn F {Z:ℂ | 0<Z.re})
    (hfar : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖F Z-K‖≤D/‖Z‖^p)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u →
      ‖F (exteriorRayPoint A 0 σ u)-K‖≤C/(1+u)^p := by
  obtain ⟨R,D,_hR,hD,hb⟩ := hfar
  let Z := fun u : ℝ => exteriorRayPoint A 0 σ u
  let g := fun u : ℝ => (((1+|u|:ℝ):ℂ)^p)*(F (Z u)-K)
  have hcZ : Continuous Z := by dsimp [Z,exteriorRayPoint];fun_prop
  have hZ (u : ℝ) : 0<(Z u).re := by simpa only [Z,exterior_ray_re,zero_mul,add_zero] using hA
  have hcF : Continuous (fun u : ℝ => F (Z u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((hF (Z u) (hZ u)).continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hZ u))).comp hcZ.continuousAt
  have hcg : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_abs)).pow p).mul
      (hcF.sub continuous_const)
  have he : ∀ᶠ u : ℝ in atTop,‖g u‖≤(1+1/A)^p*D := by
    filter_upwards [eventually_ge_atTop (max R 0)] with u hu
    have hu0 : 0≤u := (le_max_right R 0).trans hu
    obtain ⟨hw,huZ⟩ := actual_ray_norm_weight hA hσ hu0
    have hZu : 0<‖Z u‖ := by
      have h := Complex.abs_re_le_norm (Z u)
      have hre : (Z u).re=A := by simp only [Z,exterior_ray_re,zero_mul,add_zero]
      rw [hre,abs_of_pos hA] at h
      exact hA.trans_le h
    have hbr := hb (Z u) (hZ u) (((le_max_left R 0).trans hu).trans huZ)
    dsimp only [g]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ)<1+|u|),abs_of_nonneg hu0]
    calc
      _ ≤ ((1+1/A)*‖Z u‖)^p*(D/‖Z u‖^p) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hw p) hbr (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc,weighted_power_cancel D ‖Z u‖ p hZu]
  obtain ⟨C,hC,hbound⟩ := continuous_tail_bound hcg he
  refine ⟨C,hC,fun u hu => ?_⟩
  have hh := hbound u hu
  dsimp only [g] at hh
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<1+|u|),abs_of_nonneg hu] at hh
  exact (le_div_iff₀ (by positivity : (0:ℝ)<(1+u)^p)).mpr (by simpa only [mul_comm] using hh)

end RWZ.LowFrequencyBranchFirst.Uniform
