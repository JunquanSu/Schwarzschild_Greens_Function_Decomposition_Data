import RWZ.QuadrantMaximumActual

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual RW error is uniformly small throughout the closed quadrant,
not only on a fixed-width negative-axis disk. -/
theorem actual_RW_quadrant_quarter (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, 1≤R0 ∧ ∀ k : ℂ, 0≤k.re → k.im≤0 → R0≤‖k‖ →
      ‖RegularizedIncidenceQuadrant.error .axial ell hell k‖≤1/4 := by
  obtain ⟨a,C,ha,hC,hb⟩ := actual_RW_quadrant_rate ell hell
  let t := max a (4*C+1)
  have hat : a≤t := le_max_left _ _
  have hCt : 4*C+1≤t := le_max_right _ _
  have ht : 1≤t := ha.trans hat
  have ht3 : t≤t^3 := by nlinarith only [ht,sq_nonneg (t-1)]
  refine ⟨t^3,ht.trans ht3,?_⟩
  intro k hre him hn
  have har : a≤‖k‖ := hat.trans (ht3.trans hn)
  have hr := nonnegative_le_real_cube_root (by linarith) (norm_nonneg k) hn
  have hr0 : 0<‖k‖^(1/3:ℝ) := by linarith
  exact (hb k hre him har).trans ((div_le_iff₀ hr0).mpr (by linarith))

/-- Literal physical overlap on a good circle includes its NIA endpoint,
where the canonical horizon object is nonresonant by radial clearance. -/
theorem actual_value_on_good_circle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) {k : ℂ} (hre : 0≤k.re) (hn : ‖k‖=goodRadius n) :
    RegularizedIncidenceQuadrant.value p ell hell k =
      (1-Complex.exp (-(4*Real.pi:ℂ)*k))*PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k) := by
  have hsn : ‖-Complex.I*k‖=goodRadius n := by simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using hn
  have hs0 : -Complex.I*k≠0 := by
    apply norm_pos_iff.mp
    rw [hsn]
    exact good_radius_positive n
  have hs : (-Complex.I*k).im≤0 := by simpa [Complex.mul_im] using neg_nonpos.mpr hre
  rw [RegularizedIncidenceQuadrant.value,
    RegularizedIncidenceQuadrant.valueS_eq_raw_nonresonant p ell hell hs hs0
      (good_circle_horizon_nonresonant n hsn)]
  unfold RegularizedIncidenceQuadrant.rawS PhysicalIncidenceProjector.factor
  congr 3
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Actual RW incidence has a lower bound, is nonzero, and has a bounded
inverse on every sufficiently large explicit right-quarter circle. -/
theorem actual_RW_good_circle_separation (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℂ, 0≤k.re → k.im≤0 → ‖k‖=goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc .axial ell hell 1 (-Complex.I*k)‖ ∧
      PhysicalIncidence.Ainc .axial ell hell 1 (-Complex.I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc .axial ell hell 1 (-Complex.I*k))⁻¹‖≤4 := by
  obtain ⟨a,_ha,hb⟩ := actual_RW_quadrant_quarter ell hell
  filter_upwards [good_radius_atTop.eventually_ge_atTop a,
    good_radius_atTop.eventually_ge_atTop (48*Real.pi*(Real.log 12/(4*Real.pi))^2)] with n hn hgeom
  intro k hre him hkn
  have he : k=(k.re:ℂ)-Complex.I*((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp
  have hcircle : k.re^2+(-k.im)^2=(goodRadius n)^2 := by
    rw [←hkn,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hfit := hb k hre him (hn.trans_eq hkn.symm)
  rw [RegularizedIncidenceQuadrant.error,actual_value_on_good_circle .axial ell hell n hre hkn] at hfit
  have hh := incidence_nonzero_on_good_circle n k.re (-k.im)
    (PhysicalIncidence.Ainc .axial ell hell 1 (-Complex.I*k)) hre (neg_nonneg.mpr him)
    hcircle hgeom
  rw [←he] at hh
  exact hh hfit

end RWZ
