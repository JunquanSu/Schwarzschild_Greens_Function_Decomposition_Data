import RWZ.QNMFirstCorrectionCenterIntegral

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

theorem center_profile_first_matrix (ell : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R → 1≤δ*R →
      ‖centerProfileIntegral ell R δ-(1/(sqrt R:ℂ)) • firstMatrix ell‖≤C/R := by
  obtain ⟨C,hC,hb⟩ := finite_bessel_operator_error ell
  refine ⟨C/sqrt δ,div_pos hC (sqrt_pos.mpr hδ),?_⟩
  intro R hR hDR
  rw [center_profile_integral_exact ell hR δ]
  have hsub := smul_sub (1/(sqrt R:ℂ)) (finiteBesselOperator ell (δ*R)) (firstMatrix ell)
  rw [←hsub]
  have hh := (norm_smul_le (1/(sqrt R:ℂ)) (finiteBesselOperator ell (δ*R)-firstMatrix ell)).trans
    (mul_le_mul_of_nonneg_left (hb (δ*R) hDR) (norm_nonneg (1/(sqrt R:ℂ))))
  have hnorm : ‖(1/(sqrt R:ℂ))‖=1/sqrt R := by simp [abs_of_nonneg (sqrt_nonneg R)]
  rw [hnorm] at hh
  have he : (1/sqrt R)*(C/sqrt (δ*R))=(C/sqrt δ)/R := by
    rw [sqrt_mul hδ.le]
    have hr : (sqrt R)^2=R := sq_sqrt hR.le
    field_simp [(sqrt_pos.mpr hδ).ne',(sqrt_pos.mpr hR).ne']
    ring_nf
    rw [hr]
    simp
  exact hh.trans_eq he

theorem whole_disk_first_profile (ell : ℕ) {a δ : ℝ} (ha : 0≤a)
    (hδ : 0<δ) (hδ1 : δ≤1) (hδa : 8*(a+1)*δ≤1) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,besselAffineFrameDiskCutoff a≤R → 1/δ≤R →
      ∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖firstProfileIntegral ell s R δ-(1/(sqrt R:ℂ)) • firstMatrix ell‖≤C/R := by
  obtain ⟨C,hC,hcenter⟩ := center_profile_first_matrix ell hδ
  let Cf := 96*a*besselAffineFrameBound^2*firstAmplitude ell
  have hCf : 0≤Cf := by have hp:=first_amplitude_nonneg ell;dsimp [Cf];positivity
  refine ⟨Cf+C,by positivity,?_⟩
  intro R hR hRd s hs
  have hRp : 0<R := zero_lt_one.trans_le (bessel_affine_frame_cutoff_scalar ha hR).1
  have hDR : 1≤δ*R := by have hh := (div_le_iff₀ hδ).mp hRd;nlinarith only [hh]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (centerProfileIntegral ell R δ) _).trans
    ((add_le_add (frequency_profile_integral_error ell ha hR hs hδ.le hδ1 hδa)
      (hcenter R hRp hDR)).trans_eq (by dsimp [Cf];ring))

end RWZ.QNMFirstCorrection
