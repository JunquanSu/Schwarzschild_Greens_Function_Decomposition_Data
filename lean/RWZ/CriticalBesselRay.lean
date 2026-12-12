import RWZ.CriticalExteriorDomain
import RWZ.BesselMatchAction

/-! Actual RW scaled-potential consumer, on a genuine physical RHP path.
This proves a coefficient bound, not a physical connection formula. -/
namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def criticalBesselPoint (ν d : ℂ) (t : ℝ) : ℂ :=
  criticalExteriorDomainPoint + (d/ν)*(t:ℂ)

noncomputable def criticalBesselConstant (ell : ℕ) : ℝ :=
  4*(|multipoleL ell+3|+|multipoleL ell|+123)+30

noncomputable def criticalBesselCoefficient (ell : ℕ) (ν d : ℂ) (t : ℝ) : ℂ :=
  d^2 * (exteriorPotential .axial ell (criticalBesselPoint ν d t)/ν^2 -
    3/(4*(d*(t:ℂ))^2))

theorem critical_bessel_constant_pos (ell : ℕ) : 0 < criticalBesselConstant ell := by
  unfold criticalBesselConstant
  positivity

theorem critical_bessel_point_re (ν d : ℂ) (t : ℝ) :
    (criticalBesselPoint ν d t).re = (d/ν).re*t := by
  simp [criticalBesselPoint,criticalExteriorDomainPoint,Complex.mul_re]

theorem critical_bessel_point_right {ν d : ℂ} {t : ℝ}
    (hdir : 0 < (d/ν).re) (ht : 0 < t) :
    0 < (criticalBesselPoint ν d t).re := by
  rw [critical_bessel_point_re]
  exact mul_pos hdir ht

theorem critical_bessel_point_radius {ν d : ℂ} {t : ℝ}
    (hd : ‖d‖ = 1) (ht : 0 ≤ t) :
    ‖criticalBesselPoint ν d t-criticalExteriorDomainPoint‖ = t/‖ν‖ := by
  simp [criticalBesselPoint,norm_mul,norm_div,hd,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,div_eq_mul_inv,mul_comm]

theorem critical_bessel_scaled_offset {ν : ℂ} (hν : ν ≠ 0) (d : ℂ) (t : ℝ) :
    ν*criticalExteriorDomainOffset (criticalBesselPoint ν d t) = d*(t:ℂ) := by
  unfold criticalExteriorDomainOffset criticalBesselPoint
  field_simp [hν]
  ring

theorem critical_bessel_actual_coefficient :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ell : ℕ) (ν d : ℂ), ν ≠ 0 → ‖d‖ = 1 →
      0 < (d/ν).re → ∀ t : ℝ, 0 < t → t < ε*‖ν‖ →
        ‖criticalBesselCoefficient ell ν d t‖ ≤
          (criticalBesselConstant ell/Real.sqrt ‖ν‖)/(t*Real.sqrt t) := by
  obtain ⟨ε,hε,hactual⟩ := critical_exterior_domain_rw_uniform
  refine ⟨ε,hε,?_⟩
  intro ell ν d hν hd hdir t ht hsmall
  have hR : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hloc : ‖criticalBesselPoint ν d t-criticalExteriorDomainPoint‖ < ε := by
    rw [critical_bessel_point_radius hd ht.le]
    exact (div_lt_iff₀ hR).mpr hsmall
  have hb := hactual (criticalBesselPoint ν d t)
    (critical_bessel_point_right hdir ht) hloc ell ν hν
  rw [critical_bessel_scaled_offset hν,norm_mul,hd,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hb
  have hnorm : ‖criticalBesselCoefficient ell ν d t‖ =
      ‖exteriorPotential .axial ell (criticalBesselPoint ν d t)/ν^2 -
        3/(4*(d*(t:ℂ))^2)‖ := by
    simp only [criticalBesselCoefficient,norm_mul,norm_pow,hd,one_pow,one_mul]
  rw [hnorm]
  apply (le_div_iff₀ (mul_pos ht (Real.sqrt_pos.mpr ht))).mpr
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hR)).mpr
  change _ ≤ criticalBesselConstant ell at hb
  nlinarith only [hb]

end RWZ
