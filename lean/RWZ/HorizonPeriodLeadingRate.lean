import RWZ.HorizonPeriodLeadingDictionary

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The ACTUAL single horizon-period operator, on the entire fixed
frequency disk. Every actual inner and outer estimate is discharged here.
The comparison is a PHYSICAL state operator, not the wave matrix itself. -/
theorem horizon_period_leading_actual_operator_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R‖≤C/sqrt R := by
  obtain ⟨c,hc,houter⟩ := horizon_critical_outer_legs_actual_operator_error .axial ell hell a ha
  obtain ⟨Ri,hRi,hinner⟩ := horizon_critical_transfer_actual_leading_error ell hell ha
  let l := 2*Real.exp (a*Real.pi)
  let m := 6*(Real.exp 2)^2
  let d := horizonCriticalTransferErrorConstant ell
  let C := c*(m+d)*(l+c)+l*d*(l+c)+l*m*c
  let R0 := max Ri (max (besselAffineFrameDiskCutoff a) (horizonCriticalOuterLegCutoff a))
  have hd : 0<d := horizon_critical_transfer_error_constant_pos ell
  have hl : 0<l := by dsimp [l]; positivity
  have hm : 0<m := by dsimp [m]; positivity
  refine ⟨R0,C,lt_of_lt_of_le hRi (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  have hRi : Ri≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRo : horizonCriticalOuterLegCutoff a≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  obtain ⟨hR1,_,_,him⟩ := horizon_critical_outer_leg_disk ha hRo hs
  have hRp : 0<R := by linarith
  obtain ⟨hh,_,hδ,hδπ,_⟩ := horizon_critical_outer_leg_gap hR1
  let δ := 1/sqrt R
  let T := Real.pi-δ
  let F := horizonCriticalOuterLegFree s T
  let G := horizonCriticalTransferLeadingOperator s R
  let A := horizonCriticalOuterLegFlow .axial ell (1/R) (Real.pi+δ) s T
  let B := horizonCriticalInnerOperator ell R s
  let D := horizonCriticalOuterLegFlow .axial ell (1/R) 0 s T
  have hT : 0≤T := by dsimp [T,δ]; linarith
  have hTπ : T≤Real.pi := by dsimp [T,δ]; linarith
  have hA : ‖A-F‖≤c*(1/sqrt R) := by
    simpa only [A,F,T,δ,div_eq_mul_inv,one_mul] using
      houter R (Real.pi+δ) s hRo hs (Or.inr rfl) T hT le_rfl
  have hD : ‖D-F‖≤c*(1/sqrt R) := by
    simpa only [D,F,T,δ,div_eq_mul_inv,one_mul] using
      houter R 0 s hRo hs (Or.inl rfl) T hT le_rfl
  have hB : ‖B-G‖≤d*(1/sqrt R) := by
    simpa only [B,G,d,div_eq_mul_inv,one_mul] using hinner R hRi s hs
  have hF : ‖F‖≤l := horizon_period_leading_free_norm ha him hT hTπ
  have hG : ‖G‖≤m := horizon_critical_transfer_leading_norm ha hRg hs
  have hε1 : 1/sqrt R≤1 := by
    have hs1 : 1≤sqrt R := by simpa using sqrt_le_sqrt hR1
    exact (div_le_one (sqrt_pos.mpr hRp)).mpr hs1
  have hprod := horizon_period_leading_product_error A B D F G hδ.le hε1 hc.le hd.le hl.le hm.le
    hA hD hB hF hG
  have hsplit := horizon_critical_outer_legs_actual_period_split .axial ell hell hh hδ.le hδπ s
  have he : 2*(1/sqrt R)=2/sqrt R := by ring
  rw [he,←horizon_critical_transfer_outer_inner_dictionary] at hsplit
  have hmodel : F.comp (G.comp F)=horizonPeriodLeadingPhysical s R := by
    dsimp only [F,G,T,δ]
    rw [horizon_period_leading_inner_dictionary s hRp]
    exact horizon_period_leading_exact_model s R
  rw [hmodel] at hprod
  rw [hsplit]
  exact hprod.trans_eq (by dsimp [C]; ring)

end RWZ
