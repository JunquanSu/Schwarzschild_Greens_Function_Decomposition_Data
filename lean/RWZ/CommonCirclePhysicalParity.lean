import RWZ.CommonCirclePhysicalKernel
import RWZ.RegularizedIncidenceParity

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate

/-- Actual RW/Z rate with the SAME RW matching constant; the automatic
cutoff additionally clears the actual Darboux exceptional frequencies. -/
theorem actual_RWZ_quadrant_rate (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 C : ℝ, 1≤R0 ∧ 0<C ∧ ∀ k : ℂ, 0≤k.re → k.im≤0 → R0≤‖k‖ →
      ‖RegularizedIncidenceQuadrant.error p ell hell k‖≤C/(‖k‖^(1/3:ℝ)) := by
  obtain ⟨a,C,ha,hC,hb⟩ := actual_RW_quadrant_rate ell hell
  refine ⟨max a (RegularizedIncidenceParity.radius ell),C,ha.trans (le_max_left _ _),hC,?_⟩
  intro k hre him hn
  rw [RegularizedIncidenceParity.error_eq_RW p ell hell hre him ((le_max_right _ _).trans hn)]
  exact hb k hre him ((le_max_left _ _).trans hn)

theorem actual_RWZ_quadrant_quarter (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, 1≤R0 ∧ ∀ k : ℂ, 0≤k.re → k.im≤0 → R0≤‖k‖ →
      ‖RegularizedIncidenceQuadrant.error p ell hell k‖≤1/4 := by
  obtain ⟨a,ha,hb⟩ := actual_RW_quadrant_quarter ell hell
  refine ⟨max a (RegularizedIncidenceParity.radius ell),ha.trans (le_max_left _ _),?_⟩
  intro k hre him hn
  rw [RegularizedIncidenceParity.error_eq_RW p ell hell hre him ((le_max_right _ _).trans hn)]
  exact hb k hre him ((le_max_left _ _).trans hn)

/-- Actual lower bound and nonzero denominator for BOTH gravitational
potentials; no fitted scale or desired inverse premise. -/
theorem actual_RWZ_good_circle_separation (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℂ, 0≤k.re → k.im≤0 → ‖k‖=goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k)‖ ∧
      PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k))⁻¹‖≤4 := by
  obtain ⟨a,_ha,hb⟩ := actual_RWZ_quadrant_quarter p ell hell
  filter_upwards [good_radius_atTop.eventually_ge_atTop a,
    good_radius_atTop.eventually_ge_atTop (48*Real.pi*(Real.log 12/(4*Real.pi))^2)] with n hn hgeom
  intro k hre him hkn
  have he : k=(k.re:ℂ)-Complex.I*((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp
  have hcircle : k.re^2+(-k.im)^2=(goodRadius n)^2 := by
    rw [←hkn,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hfit := hb k hre him (hn.trans_eq hkn.symm)
  rw [RegularizedIncidenceQuadrant.error,actual_value_on_good_circle p ell hell n hre hkn] at hfit
  have hh := incidence_nonzero_on_good_circle n k.re (-k.im)
    (PhysicalIncidence.Ainc p ell hell 1 (-Complex.I*k)) hre (neg_nonneg.mpr him)
    hcircle hgeom
  rw [←he] at hh
  exact hh hfit

/-- Actual conjugacy extends to both banks of the lower semicircle. -/
theorem actual_RWZ_lower_circle_separation (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → ‖k‖=goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc p ell hell σ (-Complex.I*k)‖ ∧
      PhysicalIncidence.Ainc p ell hell σ (-Complex.I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc p ell hell σ (-Complex.I*k))⁻¹‖≤4 := by
  filter_upwards [actual_RWZ_good_circle_separation p ell hell] with n hn
  intro σ k hσ him hre hkn
  rcases hσ with rfl|rfl
  · exact hn k (by simpa using hre) him hkn
  · let z : ℂ := -conj k
    have hzre : 0≤z.re := by simpa [z] using hre
    have hzim : z.im≤0 := by simpa [z] using him
    have hzn : ‖z‖=goodRadius n := by simpa [z] using hkn
    have hh := hn z hzre hzim hzn
    have hs0 : -Complex.I*z≠0 := by
      apply norm_pos_iff.mp
      simpa [norm_mul,hzn] using good_radius_positive n
    have hd : 0≤(ExteriorJost.damping (-Complex.I*z) 1).re := by
      rw [RegularizedIncidenceQuadrant.damping_plus]
      simpa [Complex.mul_im] using hzre
    have hc := PhysicalIncidenceN1.incidence_conjugate p ell hell hs0 hd
    have hs : conj (-Complex.I*z)= -Complex.I*k := by simp [z]
    rw [hs] at hc
    rw [hc]
    simpa only [norm_inv,Complex.norm_conj,map_ne_zero] using hh


end RWZ
