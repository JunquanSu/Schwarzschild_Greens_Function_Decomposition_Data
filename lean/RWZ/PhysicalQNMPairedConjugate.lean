import RWZ.PhysicalQNMPairedBasic

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem conjugate_punctured (z : ℂ) :
    Tendsto (conj : ℂ → ℂ) (𝓝[≠] (conj z)) (𝓝[≠] z) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Complex.conj_conj] using
      (Complex.continuous_conj.tendsto (conj z)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    change conj w ≠ z
    intro he
    apply hw
    simpa only [Complex.conj_conj] using congrArg (conj : ℂ → ℂ) he

theorem reflected_hasDerivAt {f : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d z) :
    HasDerivAt (fun w => conj (f (conj w))) (conj d) (conj z) := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp hf).comp (conjugate_punctured z))
  convert ht using 1
  funext w
  simp only [Function.comp_apply,slope_def_field,map_div₀,map_sub,Complex.conj_conj]

theorem green_conjugate (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ}
    (hs : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s 1).re) (X Y : ℝ) :
    ContinuedUP.green .axial ell hell (-1) (conj s) X Y =
      conj (ContinuedUP.green .axial ell hell 1 s X Y) := by
  have hsn : conj s ≠ 0 := by simpa using hs
  have hW : ContinuedUP.fullW .axial ell hell (-1) (conj s) =
      conj (ContinuedUP.fullW .axial ell hell 1 s) := by
    rw [PhysicalIncidence.fullW_eq_incidence .axial ell hell (-1) hsn,
      PhysicalIncidence.fullW_eq_incidence .axial ell hell 1 hs,
      PhysicalIncidenceN1.incidence_conjugate .axial ell hell hs hd]
    simp only [map_mul,map_neg,map_ofNat]
  have hh := nia_density_canonical_conjugate .axial ell hell s (min X Y)
  rw [←PhysicalIncidenceN1.incoming_state .axial ell hell s (min X Y),
    ←PhysicalIncidenceN1.incoming_state .axial ell hell (conj s) (min X Y)] at hh
  have hH := congrArg Prod.fst hh
  dsimp only [Prod.fst] at hH
  have hu := congrArg Prod.fst (nia_density_up_state_conjugate .axial ell hell (σ:=1)
    (Or.inl rfl) hs hd (max X Y))
  change ContinuedUP.value .axial ell (-1) (conj s) (max X Y) =
    conj (ContinuedUP.value .axial ell 1 s (max X Y)) at hu
  rw [ContinuedUP.green_quotient,ContinuedUP.green_quotient,hH,hu,hW]
  simp only [map_div₀,map_mul,Prod.fst]

theorem opposite_incidence_germ (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ}
    (hs : s.im < 0) :
    PhysicalIncidence.Ainc .axial ell hell (-1) =ᶠ[𝓝 (conj s)]
      (fun w => conj (PhysicalIncidence.Ainc .axial ell hell 1 (conj w))) := by
  have hmem : conj s ∈ ExteriorJost.rayDampingDomain (-1) := by
    simpa [ExteriorJost.rayDampingDomain,ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using neg_pos.mpr hs
  filter_upwards [(ExteriorJost.ray_damping_domain_open (-1)).mem_nhds hmem] with w hw
  have h0 := ((ContinuedUP.strict_subset_closed (-1)) hw).2
  have hc0 : conj w ≠ 0 := by simpa using h0
  have hd : 0 ≤ (ExteriorJost.damping (conj w) 1).re := by
    change 0 < (ExteriorJost.damping w (-1)).re at hw
    simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using hw.le
  simpa only [Complex.conj_conj] using PhysicalIncidenceN1.incidence_conjugate .axial ell hell hc0 hd

theorem actual_opposite_simple_zero (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    PhysicalIncidence.Ainc .axial ell hell (-1) (conj (sPole ell hell n)) = 0 ∧
      deriv (PhysicalIncidence.Ainc .axial ell hell (-1)) (conj (sPole ell hell n)) ≠ 0 := by
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have he := opposite_incidence_germ ell hell hf.plus_bank
  have hd := (reflected_hasDerivAt
    (PhysicalIncidence.Ainc_strict_analytic .axial ell hell (Or.inl rfl) _ hb).differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  constructor
  · rw [he.eq_of_nhds]
    simp only [Complex.conj_conj,hf.incidence_zero,map_zero]
  · rw [hd.deriv]
    simpa using hf.incidence_simple

/-- Actual opposite-bank residue at the actual conjugate pole. Thus
q+conj(q) below is a literal pair of physical bank contributions. -/
theorem actual_opposite_residue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-conj (sPole ell hell n))*ContinuedUP.green .axial ell hell (-1) s X Y)
      (𝓝[≠] (conj (sPole ell hell n))) (𝓝 (conj (residueValue ell hell n X Y))) := by
  let z := sPole ell hell n
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp
    ((selected_green_s_residue ell hell n hf X Y).comp (conjugate_punctured z))
  have hmem : conj z ∈ ExteriorJost.rayDampingDomain (-1) := by
    simpa [ExteriorJost.rayDampingDomain,ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
      using neg_pos.mpr hf.plus_bank
  have he : ∀ᶠ w in 𝓝[≠] (conj z),
      ContinuedUP.green .axial ell hell (-1) w X Y =
        conj (ContinuedUP.green .axial ell hell 1 (conj w) X Y) := by
    have hu : ExteriorJost.rayDampingDomain (-1) ∈ 𝓝[≠] (conj z) :=
      nhdsWithin_le_nhds ((ExteriorJost.ray_damping_domain_open (-1)).mem_nhds hmem)
    filter_upwards [hu] with w hw
    have hw0 := ((ContinuedUP.strict_subset_closed (-1)) hw).2
    have hc0 : conj w ≠ 0 := by simpa using hw0
    have hd : 0 ≤ (ExteriorJost.damping (conj w) 1).re := by
      change 0 < (ExteriorJost.damping w (-1)).re at hw
      simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using hw.le
    simpa only [Complex.conj_conj] using green_conjugate ell hell hc0 hd X Y
  apply ht.congr'
  filter_upwards [he] with w hw
  rw [hw]
  simp only [Function.comp_apply,map_mul,map_sub,Complex.conj_conj]

theorem actual_time_pair (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    pairedMode ell hell n X Y T =
      Complex.exp (sPole ell hell n*(T:ℂ))*residueValue ell hell n X Y+
      Complex.exp (conj (sPole ell hell n)*(T:ℂ))*conj (residueValue ell hell n X Y) := by
  simp only [pairedMode,plusMode,map_mul,←Complex.exp_conj,Complex.conj_ofReal]

end RWZ.PhysicalQNMPaired
