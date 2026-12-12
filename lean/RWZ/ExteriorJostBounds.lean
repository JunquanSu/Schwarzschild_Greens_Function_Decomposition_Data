import RWZ.ExteriorJostRay

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem flux_bound {z : ℂ} {W : ℝ → ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    (hW : Integrable W) (hc : Continuous W) (x : ℝ) :
    ‖flux W z x‖ ≤ Real.exp (mass W/‖z‖)*pastMass W x := by
  let A := Real.exp (mass W/‖z‖)
  have hd := density_integrable hz hz0 hW hc
  have hm : AEStronglyMeasurable (fun u : ℝ => Complex.exp (-2*z*(x-u:ℝ))*density W z u)
      (volume.restrict (Iic x)) :=
    ((show Continuous (fun u : ℝ => Complex.exp (-2*z*(x-u:ℝ))) by fun_prop).aestronglyMeasurable.mul
      hd.aestronglyMeasurable).restrict
  have hb (u : ℝ) (hu : u ∈ Iic x) :
      ‖Complex.exp (-2*z*(x-u:ℝ))*density W z u‖ ≤ A*‖W u‖ := by
    rw [norm_mul,density,norm_mul]
    calc
      _ ≤ 1*(‖W u‖*A) := mul_le_mul
        (complex_horizon_damping_bound hz (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (envelope_uniform_bound hz hz0 hW hc u) (norm_nonneg _))
        (by positivity) (by norm_num)
      _ = _ := by ring
  have hi := (hW.norm.integrableOn.const_mul A).mono' hm
    (by filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu; exact hb u hu)
  rw [←flux_integral]
  calc
    _ ≤ ∫ u in Iic x, ‖Complex.exp (-2*z*(x-u:ℝ))*density W z u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic x, A*‖W u‖ := integral_mono_ae hi.norm (hW.norm.integrableOn.const_mul A)
      (by filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu; exact hb u hu)
    _ = _ := by
      rw [integral_const_mul]
      simp only [pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]
      rfl

theorem ray_total_mass (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) :
    mass (rayPotential p ell h σ) =
      (∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h σ t)+
      ∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h (-σ) t := by
  have hi := ray_potential_integrable p ell hell hh hσ
  have he : mass (rayPotential p ell h σ) =
      (∫ x in Iic (0:ℝ), ‖rayPotential p ell h σ x‖)+
      ∫ x in Ioi (0:ℝ), ‖rayPotential p ell h σ x‖ := by
    rw [←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.norm.integrableOn hi.norm.integrableOn,Iic_union_Ioi]
    simp only [mass,Measure.restrict_univ]
  rw [he]
  congr 1
  · simp only [ray_potential_norm]
    simpa only [neg_zero] using integral_comp_neg_Iic (0:ℝ) (exteriorVerticalDensity p ell h σ)
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [ray_potential_norm,vertical_density_reflect]

theorem physical_total_mass_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ h σ : ℝ, 0 < h → h ≤ 1 → (σ = 1 ∨ σ = -1) →
      mass (rayPotential p ell h σ) ≤ 2*C/h := by
  obtain ⟨C,hC,hb⟩ := exterior_physical_vertical_integral p ell hell
  refine ⟨C,hC,?_⟩
  intro h σ hh hh1 hσ
  have hσn : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [ray_total_mass p ell hell hh hσ]
  calc
    _ ≤ C/h+C/h := add_le_add (hb h σ hh hh1 hσ).2 (hb h (-σ) hh hh1 hσn).2
    _ = _ := by ring

end RWZ.ExteriorJost
