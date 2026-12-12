import RWZ.PhysicalBesselExterior
import RWZ.PhysicalBesselPotentialAction
import RWZ.ExteriorInversePotential

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Audited upper-origin root: arg(-2s)=arg(s)+pi, not the principal
sqrt(-2s) on both limiting imaginary rays. -/
noncomputable def physicalBesselExteriorRoot (ν : ℝ) (s : ℂ) : ℂ :=
  Complex.I*besselSecondSqrt (2*s/(ν:ℂ))

theorem physical_bessel_exterior_root_argument (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re) :
    0 < (2*s/(ν:ℂ)).re := by
  rw [Complex.div_ofReal_re]
  norm_num [Complex.mul_re]
  positivity

theorem physical_bessel_exterior_root_square (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re) :
    (physicalBesselExteriorRoot ν s)^2 = -2*s/(ν:ℂ) := by
  have hc : 2*s/(ν:ℂ) ∈ Complex.slitPlane :=
    Or.inl (physical_bessel_exterior_root_argument ν s hν hs)
  unfold physicalBesselExteriorRoot
  rw [mul_pow,Complex.I_sq,bessel_second_sqrt_sq hc]
  ring

theorem physical_bessel_exterior_root_norm (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re) :
    ‖physicalBesselExteriorRoot ν s‖^2 = 2*‖s‖/ν := by
  rw [←norm_pow,physical_bessel_exterior_root_square ν s hν hs,norm_div,norm_mul]
  norm_num only [norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]

theorem physical_bessel_exterior_root_cone (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re) :
    physicalBesselExteriorRoot ν s ≠ 0 ∧
    ‖physicalBesselExteriorRoot ν s‖/2 ≤ (physicalBesselExteriorRoot ν s).im ∧
    ((physicalBesselExteriorRoot ν s)^2).re < 0 := by
  let w := physicalBesselExteriorRoot ν s
  have hr : 0 ≤ w.im := by
    dsimp [w,physicalBesselExteriorRoot]
    simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using
      bessel_bounds_sqrt_re_nonneg (2*s/(ν:ℂ))
  have he : (w^2).re < 0 := by
    rw [physical_bessel_exterior_root_square ν s hν hs]
    have h := physical_bessel_exterior_root_argument ν s hν hs
    have hid : -2*s/(ν:ℂ) = -(2*s/(ν:ℂ)) := by ring
    rw [hid,Complex.neg_re]
    linarith
  have hnon : w ≠ 0 := by intro hz; simp [hz] at he
  have him : w.re^2-w.im^2 < 0 := by simpa only [pow_two,Complex.mul_re] using he
  have hn : ‖w‖^2 = w.re^2+w.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  exact ⟨hnon,by nlinarith [norm_nonneg w],he⟩

noncomputable def physicalBesselExteriorRadius : ℝ :=
  min physicalOriginRadius (Classical.choose physical_bessel_actual_exterior_branch)

theorem physical_bessel_exterior_radius_pos : 0 < physicalBesselExteriorRadius :=
  lt_min physical_origin_radius_pos (Classical.choose_spec physical_bessel_actual_exterior_branch).1

theorem physical_bessel_exterior_root_small (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re)
    (hcut : ‖s‖ < physicalBesselExteriorRadius^2*ν/2) :
    ‖physicalBesselExteriorRoot ν s‖ < physicalBesselExteriorRadius := by
  have hn := physical_bessel_exterior_root_norm ν s hν hs
  have hsq : ‖physicalBesselExteriorRoot ν s‖^2 < physicalBesselExteriorRadius^2 := by
    rw [hn]
    apply (div_lt_iff₀ hν).2
    linarith
  nlinarith [norm_nonneg (physicalBesselExteriorRoot ν s),physical_bessel_exterior_radius_pos]

theorem physical_bessel_exterior_inverse_identity (ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : 0 < s.re)
    (hcut : ‖s‖ < physicalBesselExteriorRadius^2*ν/2) :
    physicalOriginInverse (physicalBesselExteriorRoot ν s) =
      exteriorComplexRho ((π:ℂ)*Complex.I+s/(ν:ℂ)) := by
  have hsmall := physical_bessel_exterior_root_small ν s hν hs hcut
  have hc := physical_bessel_exterior_root_cone ν s hν hs
  have h := (Classical.choose_spec physical_bessel_actual_exterior_branch).2 _
    (hsmall.trans_le (min_le_right _ _)) hc.1 hc.2.1 hc.2.2
  rw [physical_bessel_exterior_root_square ν s hν hs] at h
  convert h using 2
  ring

end RWZ
