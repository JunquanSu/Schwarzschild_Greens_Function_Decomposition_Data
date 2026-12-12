import RWZ.CriticalBesselRay

/-! Both actual comparison-action rows with the actual RW coefficient.
The input f has the regular weighted norm; no physical solution is assumed. -/
namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem critical_bessel_coefficient_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {ν d : ℂ} (hd : ‖d‖ = 1) (hdir : 0 < (d/ν).re) :
    ContinuousOn (criticalBesselCoefficient ell ν d) (Ioi (0:ℝ)) := by
  intro t ht
  have hpath : ContinuousAt (criticalBesselPoint ν d) t := by
    unfold criticalBesselPoint
    fun_prop
  have hV : ContinuousAt (fun u : ℝ =>
      exteriorPotential .axial ell (criticalBesselPoint ν d u)) t :=
    ((exterior_potential_analytic .axial ell hell _
      (Or.inl (critical_bessel_point_right hdir ht))).continuousAt).comp hpath
  have hdne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
  have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden : (4:ℂ)*(d*(t:ℂ))^2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hdne htne))
  have hpoly : ContinuousAt (fun u : ℝ => (4:ℂ)*(d*(u:ℂ))^2) t := by fun_prop
  have hc : ContinuousAt (fun u : ℝ => (3:ℂ)/((4:ℂ)*(d*(u:ℂ))^2)) t :=
    continuousAt_const.div hpoly hden
  have htotal : ContinuousAt (criticalBesselCoefficient ell ν d) t :=
    continuousAt_const.mul ((hV.div_const (ν^2)).sub hc)
  exact htotal.continuousWithinAt

theorem critical_bessel_actual_action :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ell : ℕ), 2 ≤ ell →
      ∀ (ν : ℂ) (upper : Bool), ν ≠ 0 →
        0 < (besselBoundsDirection upper/ν).re →
        ∀ (S Y : ℝ), 0 < S → S < ε*‖ν‖ → 0 ≤ Y →
        ∀ f : ℝ → ℂ,
          AEStronglyMeasurable f (volume.restrict (Ioc 0 S)) →
          (∀ t ∈ Ioc 0 S, ‖f t‖ ≤ Y*besselMatchWeight false t) →
          ∀ first : Bool,
          IntegrableOn (fun t => besselMatchPathRow first upper S t *
            criticalBesselCoefficient ell ν (besselBoundsDirection upper) t * f t) (Ioc 0 S) ∧
          ‖besselMatchActionRow first upper
            (criticalBesselCoefficient ell ν (besselBoundsDirection upper)) f S‖ ≤
            4*(criticalBesselConstant ell/Real.sqrt ‖ν‖)*Y*
              besselMatchColumnConstant^2*besselMatchWeight first S := by
  obtain ⟨ε,hε,hbound⟩ := critical_bessel_actual_coefficient
  refine ⟨ε,hε,?_⟩
  intro ell hell ν upper hν hdir S Y hS hsmall hY f hfmeas hf first
  have hd : ‖besselBoundsDirection upper‖ = 1 := by
    cases upper <;> simp [besselBoundsDirection]
  have hqmeas : AEStronglyMeasurable
      (criticalBesselCoefficient ell ν (besselBoundsDirection upper)) (volume.restrict (Ioc 0 S)) :=
    ((critical_bessel_coefficient_continuous ell hell hd hdir).mono
    (show Ioc (0:ℝ) S ⊆ Ioi 0 from fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc
  apply bessel_match_actual_action_integrable_bound first upper hS
    (div_nonneg (critical_bessel_constant_pos ell).le (Real.sqrt_nonneg _)) hY _ _ hqmeas hfmeas
  · intro t ht
    exact hbound ell ν (besselBoundsDirection upper) hν hd hdir t ht.1
      (lt_of_le_of_lt ht.2 hsmall)
  · exact hf

end RWZ
