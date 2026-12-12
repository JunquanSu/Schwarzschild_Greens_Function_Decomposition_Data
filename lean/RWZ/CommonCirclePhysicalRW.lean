import RWZ.QuadrantMaximumCircle

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate

/-- Conjugacy extends the actual right-quarter estimate to BOTH physical
banks of the lower semicircle. No whole-circle error is assumed here. -/
theorem actual_RW_lower_circle_separation (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → ‖k‖=goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc .axial ell hell σ (-Complex.I*k)‖ ∧
      PhysicalIncidence.Ainc .axial ell hell σ (-Complex.I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc .axial ell hell σ (-Complex.I*k))⁻¹‖≤4 := by
  filter_upwards [actual_RW_good_circle_separation ell hell] with n hn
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
    have hc := PhysicalIncidenceN1.incidence_conjugate .axial ell hell hs0 hd
    have hs : conj (-Complex.I*z)= -Complex.I*k := by simp [z]
    rw [hs] at hc
    rw [hc]
    simpa only [norm_inv,Complex.norm_conj,map_ne_zero] using hh

end RWZ
