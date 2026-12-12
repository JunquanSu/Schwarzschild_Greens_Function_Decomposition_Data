import RWZ.QNMFirstCorrectionHorizonScale
import RWZ.HorizonCriticalCollarPotential

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual LEFT horizon source to first order, with the selected actual
Lambert branch and the real first-source phase derived internally. -/
theorem actual_horizon_first_scaled_source (ell : ℕ) :
    ∃B ξ : ℝ,0<B ∧ 0<ξ ∧ ∀ν : ℝ,0<ν → ∀s : ℂ,
      0<s.re → ‖s‖<ξ^2*ν/2 →
      (ν*sqrt ν*sqrt ‖s‖)*
        ‖horizonCriticalPotential ell (horizonCriticalPoint-s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)-
          ((1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt ν:ℂ)/(besselSecondSqrt s)^3‖≤B := by
  obtain ⟨B,hB,hb⟩ := physical_bessel_actual_laurent_remainder (multipoleL ell)
  obtain ⟨δ,hδ,hregion⟩ := Metric.mem_nhdsWithin_iff.mp hb
  obtain ⟨ε,hε,hbranch⟩ := actual_horizon_uniformizer_inverse
  let ξ := min δ (min ε 1)
  have hξ : 0<ξ := lt_min hδ (lt_min hε (by norm_num))
  have hξδ : ξ≤δ := min_le_left _ _
  have hξε : ξ≤ε := (min_le_right _ _).trans (min_le_left _ _)
  have hξ1 : ξ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have hξε2 : ξ^2/2≤ε := by nlinarith only [hξ1,hξε,hξ,sq_nonneg ξ]
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro ν hν s hs hcut
  let w := horizonRoot ν s
  let ρ := physicalOriginInverse w
  let V := complexRWPotential (multipoleL ell) ρ
  let X := horizonCriticalPoint-s/(ν:ℂ)
  have hν0 : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hs0 : s≠0 := by intro he;simp [he] at hs
  have hw0 : w≠0 := Complex.exp_ne_zero _
  have hr : 0<‖w‖ := norm_pos_iff.mpr hw0
  have hnorm : ‖w‖^2=2*‖s‖/ν := horizon_root_norm hν hs
  have hwsmall : ‖w‖<ξ := by
    have hsq : ‖w‖^2<ξ^2 := by rw [hnorm];apply (div_lt_iff₀ hν).mpr;linarith only [hcut]
    nlinarith only [hsq,hξ,norm_nonneg w]
  have hR : ‖V-3/w^4-(1-(multipoleL ell:ℂ))/w^3‖≤B/‖w‖ :=
    hregion ⟨by simpa only [mem_ball,dist_zero_right] using hwsmall.trans_le hξδ,hw0⟩
  have hX : X.re<0 := by
    dsimp [X,horizonCriticalPoint]
    simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,Complex.div_ofReal_re]
    simpa only [zero_sub] using neg_neg_of_pos (div_pos hs hν)
  have hoff : horizonCriticalOffset X= -s/(ν:ℂ) := by dsimp [horizonCriticalOffset,X];ring
  have hd : ‖X-horizonCriticalPoint‖<ε := by
    change ‖horizonCriticalOffset X‖<ε
    rw [hoff,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
    exact ((div_lt_iff₀ hν).mpr (by linarith only [hcut] : ‖s‖<ξ^2/2*ν)).trans_le hξε2
  have hi : physicalOriginInverse w=horizonCriticalRho X := by
    have he := hbranch X hX hd
    have ha : -2*horizonCriticalOffset X=2*s/(ν:ℂ) := by rw [hoff];ring
    simpa only [ha,horizonRoot,w] using he
  have hV : horizonCriticalPotential ell (horizonCriticalPoint-s/(ν:ℂ))=V := by
    change complexRWPotential (multipoleL ell) (horizonCriticalRho X)=_
    dsimp [V,ρ]
    rw [hi]
  have hw4 : w^4 = 4*s^2/(ν:ℂ)^2 := by
    calc
      _ = (w^2)^2 := by ring
      _ = _ := by rw [horizon_root_square hν hs]; ring
  have hid : horizonCriticalPotential ell (horizonCriticalPoint-s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)-
      horizonFirstTerm (multipoleL ell) ν s =
      (V-3/w^4-(1-(multipoleL ell:ℂ))/w^3)/(ν:ℂ)^2 := by
    rw [hV]
    unfold horizonFirstTerm
    change V/(ν:ℂ)^2-3/(4*s^2)-(1-(multipoleL ell:ℂ))/(ν:ℂ)^2/w^3 = _
    rw [hw4]
    field_simp [hν0,hs0,hw0]
    ring
  have hνs : (sqrt ν)^2 = ν := sq_sqrt hν.le
  have hss : (sqrt ‖s‖)^2 = ‖s‖ := sq_sqrt (norm_nonneg _)
  have hns : ν*‖w‖^2 = 2*‖s‖ := by
    nlinarith only [(eq_div_iff (ne_of_gt hν)).mp hnorm]
  have hden0 : sqrt ν*sqrt ‖s‖ ≤ ν*‖w‖ := by
    have hsq : (sqrt ν*sqrt ‖s‖)^2 ≤ (ν*‖w‖)^2 := by
      rw [mul_pow,hνs,hss,mul_pow]
      nlinarith [norm_nonneg s]
    exact (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (mul_nonneg hν.le hr.le)).mp hsq
  have hden : ν*sqrt ν*sqrt ‖s‖ ≤ ν^2*‖w‖ := by
    have h := mul_le_mul_of_nonneg_left hden0 hν.le
    nlinarith only [h]
  have hRmul := (le_div_iff₀ hr).mp hR
  rw [←horizon_first_term_source_phase (multipoleL ell) ν s hν hs0,hid]
  calc
    _ ≤ (ν^2*‖w‖)*‖(V-3/w^4-(1-(multipoleL ell:ℂ))/w^3)/(ν:ℂ)^2‖ :=
      mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    _ = ‖w‖*‖V-3/w^4-(1-(multipoleL ell:ℂ))/w^3‖ := by
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
      field_simp
      ring
    _ ≤ B := by nlinarith only [hRmul]


end RWZ.QNMFirstCorrection
