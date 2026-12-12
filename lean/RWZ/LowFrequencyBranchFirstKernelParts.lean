import RWZ.LowFrequencyBranchFirstFiniteJet

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_ray_log_minus_one_derivative {A σ : ℝ} (hA : 0 < A) (v : ℝ) :
    HasDerivAt (fun a : ℝ => Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1))
      (speed σ/exteriorAnalyticRho (exteriorRayPoint A 0 σ v)) v := by
  have hZ : exteriorRayPoint A 0 σ v ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ v).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hi := exterior_analytic_inverse _ hZ
  have hn := exterior_slit_rho_ne_zero hi.1
  have h1 := Complex.slitPlane_ne_zero hi.1
  have hh := (Complex.hasDerivAt_log hi.1).comp (exteriorRayPoint A 0 σ v)
    ((low_frequency_amplitude_sheet_rho_derivative _ hZ).sub_const 1)
  apply (low_frequency_amplitude_vertical_comp_derivative A σ v hh).congr_deriv
  dsimp [lowFrequencyAmplitudeF]
  field_simp [hn,h1]

theorem actual_zero_reference_ratio (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (u a : ℝ) :
    (lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ a))^2 =
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))^(2*ell)/
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^(2*ell) := by
  have hZ (v : ℝ) : exteriorRayPoint A 0 σ v ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ v).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (v : ℝ) := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ v)).1
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  rw [zero_reference,zero_reference,mul_comm 2 ell,pow_mul,pow_mul]
  field_simp [hc,hr u,hr a]
  ring

/-- Exact actual inverse-sheet integration by parts removes the two
large logarithms BEFORE estimating the finite kernel frequency jet. -/
theorem actual_kernel_jet_parts (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    deriv (fun s : ℂ => finiteKernel ell s A σ t u) 0 =
      -(2/(exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^(2*ell))*
        ∫ a in t..u, (radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))-
          radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))/
            exteriorAnalyticRho (exteriorRayPoint A 0 σ a) := by
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  let B := fun a : ℝ => radialPrimitive (2*ell) (r a)
  let L := fun a : ℝ => Complex.log (r a-1)
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : r a ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hdB (a : ℝ) : HasDerivAt B (speed σ*(r a)^(2*ell)) a :=
    low_frequency_amplitude_vertical_comp_derivative A σ a (actual_primitive_spatial_derivative ell (hZ a))
  have hdL (a : ℝ) : HasDerivAt L (speed σ/r a) a := actual_ray_log_minus_one_derivative hA a
  have hcB : Continuous B := continuous_iff_continuousAt.mpr (fun a => (hdB a).continuousAt)
  have hcL : Continuous L := continuous_iff_continuousAt.mpr (fun a => (hdL a).continuousAt)
  have hcr : Continuous r := actual_ray_rho_continuous hA
  have hd (a : ℝ) : HasDerivAt (fun b => ((B b-B t)*(L b-L u))/speed σ)
      ((r a)^(2*ell)*(L a-L u)+(B a-B t)/r a) a := by
    apply ((((hdB a).sub_const (B t)).mul ((hdL a).sub_const (L u))).div_const (speed σ)).congr_deriv
    field_simp
    ring
  have hiA : IntervalIntegrable (fun a => (r a)^(2*ell)*(L a-L u)) volume t u :=
    ((hcr.pow (2*ell)).mul (hcL.sub continuous_const)).intervalIntegrable t u
  have hiB : IntervalIntegrable (fun a => (B a-B t)/r a) volume t u :=
    ((hcB.sub continuous_const).div hcr hr).intervalIntegrable t u
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hiA.add hiB)
  simp only [sub_self,mul_zero,zero_mul,zero_div,sub_zero] at hid
  rw [intervalIntegral.integral_add hiA hiB] at hid
  have hparts : (∫ a in t..u,(r a)^(2*ell)*(L a-L u)) = -(∫ a in t..u,(B a-B t)/r a) := by
    linear_combination hid
  rw [(actual_finite_kernel_zero_jet ell hell hA t u htu).deriv]
  have he : (∫ a in t..u, 2*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1))*
        (lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ a))^2) =
      (2/(r u)^(2*ell))*(∫ a in t..u,(r a)^(2*ell)*(L a-L u)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a _
    dsimp only
    rw [actual_zero_reference_ratio ell hA u a]
    dsimp only [r,L]
    ring
  rw [he,hparts]
  dsimp only [r,B]
  ring

end RWZ.LowFrequencyBranchFirst.Frequency
