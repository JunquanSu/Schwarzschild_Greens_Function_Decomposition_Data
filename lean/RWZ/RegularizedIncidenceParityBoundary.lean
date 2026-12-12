import RWZ.RegularizedIncidenceParityGeometry

namespace RWZ.RegularizedIncidenceParity
open Set Filter Metric Complex Real ExteriorJost
open scoped Topology

/-- Exact ordinary plus-bank equality for the actual regularized
families at every strict right-half-k-plane point. -/
theorem actual_F_strict_parity (ell : ℕ) (hell : 2 ≤ ell) {k : ℂ} (hk : 0 < k.re) :
    RegularizedIncidenceQuadrant.value .polar ell hell k=
      RegularizedIncidenceQuadrant.value .axial ell hell k := by
  have hd : -I*k ∈ rayDampingDomain 1 := by
    change 0 < (damping (-I*k) 1).re
    rw [RegularizedIncidenceQuadrant.damping_plus]
    simpa [Complex.mul_im] using hk
  rw [RegularizedIncidenceQuadrant.value_eq_actual .polar ell hell hk,
    RegularizedIncidenceQuadrant.value_eq_actual .axial ell hell hk,
    actual_Ainc_strict_parity ell hell (Or.inl rfl) hd]

noncomputable def approach (k : ℂ) (n : ℕ) : ℂ :=
  k+((1/((n:ℝ)+1):ℝ):ℂ)*(1-I)

theorem approach_tendsto (k : ℂ) : Tendsto (approach k) atTop (𝓝 k) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.ofReal.mul_const (1-I)).const_add k
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using ht

theorem approach_strict {k : ℂ} (hre : 0 ≤ k.re) (him : k.im ≤ 0) (n : ℕ) :
    0 < (approach k n).re ∧ (approach k n).im < 0 := by
  have hp : 0 < 1/((n:ℝ)+1) := by positivity
  simp only [approach,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_re,Complex.one_re,Complex.I_re,mul_zero,
    zero_mul,sub_zero,mul_one,Complex.add_im,Complex.mul_im,Complex.sub_im,
    Complex.one_im,Complex.I_im,zero_sub,zero_add,mul_neg,add_zero]
  constructor <;> linarith

theorem approach_within (p : Parity) (ell : ℕ) {k : ℂ}
    (hre : 0 ≤ k.re) (him : k.im ≤ 0)
    (hn : RegularizedIncidenceQuadrant.originRadius p ell < ‖k‖) :
    Tendsto (approach k) atTop (𝓝[RegularizedIncidenceQuadrant.closedExterior p ell] k) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨approach_tendsto k,?_⟩
  have hm := (approach_tendsto k).norm.eventually (eventually_ge_nhds hn)
  filter_upwards [hm] with n hn'
  exact ⟨(approach_strict hre him n).1.le,(approach_strict hre him n).2.le,hn'⟩

/-- The closed axes and every high NIA lattice value follow from the
TRUE closed-bank regularized continuities. Raw assigned pole values
never occur in this limit argument. -/
theorem actual_F_closed_parity (ell : ℕ) (hell : 2 ≤ ell) {k : ℂ}
    (hre : 0 ≤ k.re) (him : k.im ≤ 0) (hn : radius ell ≤ ‖k‖) :
    RegularizedIncidenceQuadrant.value .polar ell hell k=
      RegularizedIncidenceQuadrant.value .axial ell hell k := by
  have hR : RegularizedIncidenceQuadrant.originRadius .axial ell < ‖k‖ :=
    (radius_origins ell).1.trans_le hn
  have hZ : RegularizedIncidenceQuadrant.originRadius .polar ell < ‖k‖ :=
    (radius_origins ell).2.trans_le hn
  have hcR := RegularizedIncidenceQuadrant.value_continuous_closed_exterior .axial ell hell
    k ⟨hre,him,hR.le⟩
  have hcZ := RegularizedIncidenceQuadrant.value_continuous_closed_exterior .polar ell hell
    k ⟨hre,him,hZ.le⟩
  have hlR := hcR.tendsto.comp (approach_within .axial ell hre him hR)
  have hlZ := hcZ.tendsto.comp (approach_within .polar ell hre him hZ)
  have he : (fun n => RegularizedIncidenceQuadrant.value .polar ell hell (approach k n))=
      (fun n => RegularizedIncidenceQuadrant.value .axial ell hell (approach k n)) :=
    funext (fun n => actual_F_strict_parity ell hell (approach_strict hre him n).1)
  change Tendsto (fun n => RegularizedIncidenceQuadrant.value .polar ell hell (approach k n)) atTop _ at hlZ
  rw [he] at hlZ
  exact tendsto_nhds_unique hlZ hlR

theorem actual_error_closed_parity (ell : ℕ) (hell : 2 ≤ ell) {k : ℂ}
    (hre : 0 ≤ k.re) (him : k.im ≤ 0) (hn : radius ell ≤ ‖k‖) :
    RegularizedIncidenceQuadrant.error .polar ell hell k=
      RegularizedIncidenceQuadrant.error .axial ell hell k := by
  unfold RegularizedIncidenceQuadrant.error
  rw [actual_F_closed_parity ell hell hre him hn]

theorem actual_F_NIA_parity (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : radius ell ≤ ν) :
    RegularizedIncidenceQuadrant.value .polar ell hell (-I*(ν:ℂ))=
      RegularizedIncidenceQuadrant.value .axial ell hell (-I*(ν:ℂ)) := by
  have hp : 0 < ν := lt_of_lt_of_le (by linarith [radius_one ell] : 0 < radius ell) hν
  apply actual_F_closed_parity ell hell
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]; linarith
  · simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using hν

/-- Literal equality of the ACTUAL analytic NIA charts, not the raw
normalization-pole products. In particular this includes all high N/2. -/
theorem actual_hatA_NIA_parity (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : radius ell ≤ ν) :
    PhysicalIncidenceProjector.hatA .polar ell hell 1 ν 1 (-(ν:ℂ))=
      PhysicalIncidenceProjector.hatA .axial ell hell 1 ν 1 (-(ν:ℂ)) := by
  have hR : PhysicalIncidenceProjector.threshold .axial ell 1 ≤ ν :=
    (le_max_right _ _).trans ((radius_origins ell).1.le.trans hν)
  have hZ : PhysicalIncidenceProjector.threshold .polar ell 1 ≤ ν :=
    (le_max_right _ _).trans ((radius_origins ell).2.le.trans hν)
  have he := actual_F_NIA_parity ell hell hν
  rwa [RegularizedIncidenceQuadrant.value_NIA_eq_hatA .polar ell hell hZ,
    RegularizedIncidenceQuadrant.value_NIA_eq_hatA .axial ell hell hR] at he

theorem high_lattice_parity (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      PhysicalIncidenceProjector.hatA .polar ell hell 1 ((N:ℝ)/2) 1 (-((N:ℂ)/2))=
        PhysicalIncidenceProjector.hatA .axial ell hell 1 ((N:ℝ)/2) 1 (-((N:ℂ)/2)) := by
  obtain ⟨N0,hN0⟩ := exists_nat_gt (2*radius ell)
  refine ⟨N0,?_⟩
  intro N hN
  have hc : (N0:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hr : radius ell ≤ (N:ℝ)/2 := by linarith
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    actual_hatA_NIA_parity ell hell hr

end RWZ.RegularizedIncidenceParity
