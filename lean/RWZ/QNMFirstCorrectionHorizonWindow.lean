import RWZ.QNMFirstCorrectionHorizonProfile
import RWZ.CriticalCollarPotentialODE

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual physical q on a delta*R window; delta and every bound are proved. -/
theorem horizon_long_window (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → besselAffineFrameDiskCutoff a≤R ∧
        ∀s : ℂ,‖s+(R:ℂ)‖≤a →
          Continuous (horizonCriticalCoefficient ell s R) ∧
          ∀t∈window δ R,BesselAffineFrameStrip (besselAffineFrameDiskPoint s R t) ∧
            ‖horizonCriticalCoefficient ell s R t‖≤(C/sqrt R)/
              (‖besselAffineFrameDiskPoint s R t‖*sqrt ‖besselAffineFrameDiskPoint s R t‖) := by
  obtain ⟨ξ,C,hξ,hC,hp⟩ := horizon_weighted_profile ell
  let δ := min (1/(16*(a+1))) (min (ξ^2/8) 1)
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδξ : δ≤ξ^2/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : 8*(a+1)*δ≤1 := by
    have hh := (le_div_iff₀ (show 0<16*(a+1) by positivity)).mp (min_le_left (1/(16*(a+1))) (min (ξ^2/8) 1))
    change δ*(16*(a+1))≤1 at hh
    nlinarith
  let R0 := max (besselAffineFrameDiskCutoff a) (1/δ)
  have hR0 : 0<R0 := (one_div_pos.mpr hδ).trans_le (le_max_right _ _)
  refine ⟨δ,R0,4*C,hδ,hδ1,hδa,hR0,by positivity,?_⟩
  intro R hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans hR
  have hRδ : 1/δ≤R := (le_max_right _ _).trans hR
  have hRp : 0<R := hR0.trans_le hR
  have hRs : 0<sqrt R := sqrt_pos.mpr hRp
  have hδR : 1≤δ*R := by have hh := (div_le_iff₀ hδ).mp hRδ; nlinarith only [hh]
  refine ⟨hRg,?_⟩
  intro s hs
  have hs0 : s≠0 := by
    intro he
    have hr := (bessel_affine_frame_disk_ratio ha hRg hs).1
    simp [he] at hr
    norm_num at hr
  refine ⟨horizon_critical_collar_coefficient_continuous ell hs0 hRp,?_⟩
  intro t ht
  have htAbs : |t|≤δ*R := abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht)
  have hstrip := long_disk_strip ha hRg hs hδ.le hδa htAbs
  have hD : ‖rightPoint t‖≤1+|t| := by simpa [rightPoint,norm_mul] using norm_sub_le (1:ℂ) (I*(t:ℂ))
  have hcut : ‖rightPoint t‖<ξ^2*R/2 := by
    have hh : 2*δ*R≤ξ^2*R/4 := by nlinarith only [mul_le_mul_of_nonneg_right hδξ hRp.le]
    have hpos : 0<ξ^2*R := mul_pos (sq_pos_of_pos hξ) hRp
    nlinarith only [hD,htAbs,hδR,hh,hpos]
  have hb := hp R a t s hRp (bessel_affine_frame_cutoff_two_radius ha hRg).2 hs hcut
  have hZup : ‖besselAffineFrameDiskPoint s R t‖≤2*‖rightPoint t‖ := by
    change ‖(s/(R:ℂ))*rightPoint t‖≤_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bessel_affine_frame_disk_ratio ha hRg hs).2 (norm_nonneg _)
  have hZroot : sqrt ‖besselAffineFrameDiskPoint s R t‖≤2*sqrt ‖rightPoint t‖ := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (show 0≤2*sqrt ‖rightPoint t‖ by positivity)).mp
    rw [sq_sqrt (norm_nonneg _),mul_pow,sq_sqrt (norm_nonneg _)]
    nlinarith only [hZup,norm_nonneg (rightPoint t)]
  have hprod : ‖besselAffineFrameDiskPoint s R t‖*sqrt ‖besselAffineFrameDiskPoint s R t‖≤
      4*(‖rightPoint t‖*sqrt ‖rightPoint t‖) := by
    have hh := mul_le_mul hZup hZroot (sqrt_nonneg _) (by positivity : 0≤2*‖rightPoint t‖)
    nlinarith only [hh]
  have hweighted : (sqrt R*‖besselAffineFrameDiskPoint s R t‖*sqrt ‖besselAffineFrameDiskPoint s R t‖)*
      ‖horizonCriticalCoefficient ell s R t‖≤4*C := by
    have hh := mul_le_mul_of_nonneg_left hprod
      (show 0≤sqrt R*‖horizonCriticalCoefficient ell s R t‖ by positivity)
    nlinarith only [hh,hb]
  have hzpos : 0<‖besselAffineFrameDiskPoint s R t‖ := by
    have hh := bessel_affine_frame_disk_clearance ha hRg hs t
    have hn := (bessel_frame_perturbation_point_norm (by norm_num : (0:ℝ)<1) t).1
    linarith
  refine ⟨hstrip,?_⟩
  apply (le_div_iff₀ (mul_pos hzpos (sqrt_pos.mpr hzpos))).mpr
  apply (le_div_iff₀ hRs).mpr
  nlinarith only [hweighted]

end RWZ.QNMFirstCorrection
