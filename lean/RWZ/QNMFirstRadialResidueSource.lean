import RWZ.QNMFirstRadialResidueRate
import RWZ.PhysicalQNMPairedPhysical

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Actual source+1 s/k residues and genuine opposite-bank conjugate
residue for the SAME selected physical simple poles. Root and simple-W
guards are automatic, not desired-residue premises. -/
theorem actual_source_dictionaries (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →∀X Y : ℝ,
      Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
        (𝓝[≠] (sPole ell hell n)) (𝓝 (residueValue ell hell n X Y)) ∧
      Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-I*k) X Y)
        (𝓝[≠] (kPole ell hell n)) (𝓝 (I*residueValue ell hell n X Y)) ∧
      Tendsto (fun s : ℂ=>(s-conj (sPole ell hell n))*ContinuedUP.green .axial ell hell (-1) s X Y)
        (𝓝[≠] (conj (sPole ell hell n))) (𝓝 (conj (residueValue ell hell n X Y))) ∧
      (∀ᶠ s : ℂ in 𝓝[≠] (sPole ell hell n),
        derivWithin (fun X=>ContinuedUP.green .axial ell hell 1 s X Y) (Ici Y) Y-
          derivWithin (fun X=>ContinuedUP.green .axial ell hell 1 s X Y) (Iic Y) Y=1) := by
  obtain ⟨N0,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨N0,?_⟩
  intro n hn X Y
  have hf := hroots n hn
  refine ⟨selected_green_s_residue ell hell n hf X Y,?_,
    PhysicalQNMPaired.actual_opposite_residue ell hell n hf X Y,selected_source_near_root ell hell n hf Y⟩
  convert selected_green_k_residue ell hell n hf X Y using 1
  unfold residueValue
  ring

/-- Exact geometry models, all evaluated at ACTUAL s; no center substitution. -/
theorem first_residue_positive (ell : ℕ) (R : ℝ) (s : ℂ) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    firstResidueModel ell R s X Y= -(eta ell R:ℂ)/(4*(π:ℂ)*s*PhysicalIncidenceN1.mu s) := by
  rw [first_residue_model_explicit]
  simp only [profileValue,if_pos hX,if_pos hY,mul_one,neg_div]

theorem first_residue_negative (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    {X Y : ℝ} (hX : X<0) (hY : Y<0) :
    firstResidueModel ell R s X Y=
      (PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)^2/
        (16*(π:ℂ)*s*PhysicalIncidenceN1.mu s*(eta ell R:ℂ)) := by
  rw [first_residue_model_explicit]
  simp only [profileValue,if_neg (not_lt.mpr hX.le),if_neg (not_lt.mpr hY.le),negativeProfile]
  by_cases hs : s=0
  · simp [hs]
  · field_simp [hs,eta_complex_nonzero ell hell R,Complex.I_ne_zero,PhysicalIncidenceN1.mu_nonzero s,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    all_goals try simp only [Complex.I_sq,Complex.inv_I]
    all_goals field_simp [hs,eta_complex_nonzero ell hell R,PhysicalIncidenceN1.mu_nonzero s,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    all_goals ring
    have he : (eta ell R:ℂ)*((eta ell R:ℂ)⁻¹)^2=(eta ell R:ℂ)⁻¹ := by
      rw [pow_two,←mul_assoc,mul_inv_cancel₀ (eta_complex_nonzero ell hell R),one_mul]
    linear_combination (((PhysicalIncidenceN1.mu s)^4-2*(PhysicalIncidenceN1.mu s)^2+1)*
      ((PhysicalIncidenceN1.mu s)⁻¹)^3*((π:ℂ)⁻¹)*s⁻¹/16)*he

theorem first_residue_cross (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    {X Y : ℝ} (hX : X<0) (hY : 0<Y) :
    firstResidueModel ell R s X Y=
      Complex.I*(1-(PhysicalIncidenceN1.mu s)⁻¹^2)/(8*(π:ℂ)*s) := by
  rw [first_residue_model_explicit]
  simp only [profileValue,if_neg (not_lt.mpr hX.le),if_pos hY,mul_one,negativeProfile]
  by_cases hs : s=0
  · simp [hs]
  · field_simp [hs,eta_complex_nonzero ell hell R,Complex.I_ne_zero,PhysicalIncidenceN1.mu_nonzero s,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    all_goals try simp only [Complex.I_sq,Complex.inv_I]
    all_goals field_simp [hs,eta_complex_nonzero ell hell R,PhysicalIncidenceN1.mu_nonzero s,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    all_goals ring

theorem first_residue_reciprocal (ell : ℕ) (R : ℝ) (s : ℂ) (X Y : ℝ) :
    firstResidueModel ell R s X Y=firstResidueModel ell R s Y X := by
  unfold firstResidueModel;ring

end RWZ.QNMFirstRadialResidue
