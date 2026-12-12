import RWZ.RightPIAStrengthControls

namespace RWZ
open Set Filter MeasureTheory Complex ExteriorJost
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000

theorem cut_reality_inverse_conjugate {X : ℂ} (hX : 0 < X.re) :
    exteriorAnalyticRho (conj X) = conj (exteriorAnalyticRho X) := by
  rw [exterior_analytic_rho_right (conj X) (by simpa using hX),
    exterior_analytic_rho_right X hX,exterior_complex_conjugate X hX]

theorem cut_reality_potential_conjugate (p : Parity) (ell : ℕ) {X : ℂ} (hX : 0 < X.re) :
    exteriorPotential p ell (conj X) = conj (exteriorPotential p ell X) := by
  unfold exteriorPotential
  rw [cut_reality_inverse_conjugate hX]
  cases p <;> simp [exteriorRadialQ,complexRWPotential,complexZerilliPotential,map_ofNat]

theorem cut_reality_speed_conjugate (σ : ℝ) : speed (-σ) = conj (speed σ) := by
  simp [speed]

theorem cut_reality_line_conjugate (X : ℂ) (σ u : ℝ) :
    linePoint (conj X) (-σ) u = conj (linePoint X σ u) := by
  simp [linePoint,cut_reality_speed_conjugate]

theorem cut_reality_base_conjugate (p : Parity) (ell : ℕ) {X : ℂ} (hX : 0 < X.re) (σ u : ℝ) :
    basePotential p ell (conj X) (-σ) u = conj (basePotential p ell X σ u) := by
  unfold basePotential
  rw [cut_reality_line_conjugate,cut_reality_potential_conjugate p ell (by simpa [line_point_re] using hX)]
  simp

theorem cut_reality_ray_potential_conjugate (p : Parity) (ell : ℕ) {h : ℝ} (hh : 0 < h) (σ u : ℝ) :
    rayPotential p ell h (-σ) u = conj (rayPotential p ell h σ u) := by
  rw [←base_potential_real p ell h (-σ),←base_potential_real p ell h σ]
  simpa only [Complex.conj_ofReal] using cut_reality_base_conjugate p ell (X:=(h:ℂ)) hh σ u

end RWZ
