import RWZ.PhysicalBesselExteriorRoot

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_exterior_local_data (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re)
    (hcut : ‖s‖ < physicalBesselExteriorRadius^2*ν/2) :
    ‖physicalOriginInverse (physicalBesselExteriorRoot ν s)‖ < 1/8 ∧
    physicalOriginInverse (physicalBesselExteriorRoot ν s) ≠ 0 ∧
    (ν:ℂ)*physicalOriginPhase (physicalOriginInverse (physicalBesselExteriorRoot ν s)) = s := by
  have hsmall := physical_bessel_exterior_root_small ν s hν hs hcut
  have hspec := physical_origin_radius_spec _ (hsmall.trans_le (min_le_left _ _))
  have hc := physical_bessel_exterior_root_cone ν s hν hs
  refine ⟨hspec.2.1,?_,?_⟩
  · intro hz
    have h := hspec.2.2.2
    rw [hz,physical_origin_uniformizer_zero] at h
    exact hc.1 h.symm
  · rw [hspec.2.2.1,physical_bessel_exterior_root_square ν s hν hs]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hν)]
    ring

/-- Actual exterior potential, on the actual upper-origin physical sheet.
The radius is independent of ell and nu; no inverse estimate or WKB premise. -/
theorem physical_bessel_exterior_actual_perturbation (ell : ℕ) (ν : ℝ) (s : ℂ)
    (hν : 0 < ν) (hs : 0 < s.re) (hcut : ‖s‖ < physicalBesselExteriorRadius^2*ν/2) :
    ‖s‖*sqrt ‖s‖*
      ‖exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)‖ ≤
      (|multipoleL ell+3|+|multipoleL ell|+60)/sqrt ν := by
  have hd := physical_bessel_exterior_local_data ν s hν hs hcut
  have hν0 : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hν)
  have hX : 0 < ((π:ℂ)*Complex.I+s/(ν:ℂ)).re := by
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,zero_add,
      Complex.div_ofReal_re] using div_pos hs hν
  have hid : exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2) =
      physicalBesselPerturbation (multipoleL ell) (ν:ℂ)
        (physicalOriginInverse (physicalBesselExteriorRoot ν s)) := by
    unfold physicalBesselPerturbation exteriorPotential
    rw [exterior_analytic_rho_right _ hX,←physical_bessel_exterior_inverse_identity ν s hν hs hcut,hd.2.2]
    unfold exteriorRadialQ
    ring
  have hb := physical_bessel_perturbation_weighted (multipoleL ell) (ν:ℂ)
    (physicalOriginInverse (physicalBesselExteriorRoot ν s)) hν0 hd.1.le hd.2.1
  rw [hd.2.2] at hb
  rw [hid]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν] using hb

end RWZ
