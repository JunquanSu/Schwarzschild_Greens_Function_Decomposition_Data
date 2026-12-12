import RWZ.QNMFirstCorrectionHorizonInner
import RWZ.QNMFirstCorrectionHorizonPhase

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_model_bound_on_disk (ell : ℕ) {a R δ : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) :
    ‖horizonLongModel ell R δ s‖≤12*(Real.exp 2)^2*(1+‖horizonFirstMatrix ell‖) := by
  have hR1 : 1≤R := (bessel_affine_frame_cutoff_scalar ha hR).1
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have hstrip (b : Bool) : BesselAffineFrameStrip
      (horizonCriticalScaled s R (longEndpoint b δ R)) := by
    rw [horizon_critical_collar_affine,bessel_affine_frame_disk_point_affine]
    exact long_path_strip ha hR hs hδ hδa _ (long_endpoint_mem b (by positivity))
  have hss : BesselAffineFrameStrip (horizonCriticalScaled s R (-δ*R)) := by
    simpa only [longEndpoint,if_true] using hstrip true
  have hes : BesselAffineFrameStrip (horizonCriticalScaled s R (δ*R)) := by
    simpa only [longEndpoint,Bool.false_eq_true,if_false] using hstrip false
  exact horizon_long_model_bound ell hR1
    (abs_le.mpr ⟨hss.1,by linarith only [hss.2]⟩)
    (abs_le.mpr ⟨hes.1,by linarith only [hes.2]⟩)

/-- Actual complete positive horizon period, including the original two
outer legs and both rows, with explicit first correction and O(1/R).
Only the physical integer multipole and fixed disk width are inputs. -/
theorem actual_period_physical_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s‖≤C/R := by
  obtain ⟨δ,Ri,d,hδ,hδ1,hδa,hRi,hd,hinner⟩ := actual_horizon_inner_first ell hell ha
  have hδπ : δ≤π := by linarith only [hδ1,Real.two_le_pi]
  obtain ⟨c,hc,houter⟩ := horizon_fixed_outer_operator_error .axial ell hell a ha hδ hδπ
  let l := 2*Real.exp (a*π)
  let m := 12*(Real.exp 2)^2*(1+‖horizonFirstMatrix ell‖)
  let C := c*(m+d)*(l+c)+l*d*(l+c)+l*m*c
  have hl : 0<l := by dsimp [l];positivity
  have hm : 0<m := by dsimp [m];positivity
  refine ⟨max Ri (max (besselAffineFrameDiskCutoff a) (horizonCriticalOuterLegCutoff a)),C,
    hRi.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRiR : Ri≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRo : horizonCriticalOuterLegCutoff a≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  obtain ⟨hR1,_,_,him⟩ := horizon_critical_outer_leg_disk ha hRo hs
  have hRp : 0<R := zero_lt_one.trans_le hR1
  let T := π-δ
  let F := horizonCriticalOuterLegFree s T
  let G := horizonLongModel ell R δ s
  let A := horizonCriticalOuterLegFlow .axial ell (1/R) (π+δ) s T
  let B := horizonLongInner ell R δ s
  let D := horizonCriticalOuterLegFlow .axial ell (1/R) 0 s T
  have hT : 0≤T := sub_nonneg.mpr hδπ
  have hTπ : T≤π := by dsimp [T];linarith only [hδ]
  have hA : ‖A-F‖≤c*(1/R) := by
    simpa only [A,F,T,div_eq_mul_inv,one_mul] using houter R (π+δ) s hRo hs (Or.inr rfl) T hT le_rfl
  have hD : ‖D-F‖≤c*(1/R) := by
    simpa only [D,F,T,div_eq_mul_inv,one_mul] using houter R 0 s hRo hs (Or.inl rfl) T hT le_rfl
  have hB : ‖B-G‖≤d*(1/R) := by
    simpa only [B,G,div_eq_mul_inv,one_mul] using hinner R hRiR s hs
  have hF : ‖F‖≤l := horizon_period_leading_free_norm ha him hT hTπ
  have hG : ‖G‖≤m := horizon_model_bound_on_disk ell ha hRg hs hδ.le hδa
  have hε1 : 1/R≤1 := (div_le_one hRp).mpr hR1
  have hprod := horizon_period_leading_product_error A B D F G (by positivity) hε1 hc.le hd.le hl.le hm.le
    hA hD hB hF hG
  have hsplit := horizon_critical_outer_legs_actual_period_split .axial ell hell
    (one_div_pos.mpr hRp) hδ.le hδπ s
  have hmodel : F.comp (G.comp F)=horizonCorrectedPeriodPhysical ell R s :=
    horizon_corrected_exact_period ell hRp δ s
  rw [hmodel] at hprod
  rw [hsplit]
  exact hprod.trans_eq (by dsimp [C];ring)

end RWZ.QNMFirstCorrection
