import RWZ.QNMParityTransferSharpNegative

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric MeasureTheory PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def spatialSign (X : ℝ) : ℂ := if 0<X then 1 else -1
noncomputable def slopeDefect (X : ℝ) (v : RadialState) : ℂ := if 0<X then v.1+v.2 else v.1-v.2

theorem slope_smul (X : ℝ) (a : ℂ) (v : RadialState) : slopeDefect X (a • v)=a*slopeDefect X v := by
  by_cases hx : 0<X
  · simp only [slopeDefect,if_pos hx,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add]
  · simp only [slopeDefect,if_neg hx,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_sub]

theorem actual_hatted_slope_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : X≠0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖slopeDefect X (QNMResidueAllPositions.weightedH ell hell R s X)‖≤C/R := by
  by_cases hx : 0<X
  · simpa only [slopeDefect,if_pos hx,QNMResidueAllPositions.weightedH_positive hx] using
      actual_positive_horizon_slope ell hell ha hx
  · have hxn : X<0 := lt_of_le_of_ne (le_of_not_gt hx) hX
    simpa only [slopeDefect,if_neg hx,QNMResidueAllPositions.weightedH_negative hxn] using
      actual_negative_horizon_slope ell hell ha hxn

/-- Sharp actual normalized wave direction on the WHOLE frequency disk,
with safe actual Bhat derived internally. -/
theorem actual_mode_slope_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : X≠0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖slopeDefect X (QNMResidueAllPositions.mode ell hell R s X)‖≤C/R := by
  obtain ⟨Rh,CH,hRh,hCH,hH⟩ := actual_hatted_slope_ready ell hell ha hX
  obtain ⟨Rb,_hRb,hB⟩ := QNMResidueAllPositions.actual_hatB_safe ell hell ha
  let F := PhysicalIncidenceN1.muBound a
  have hF : 0<F := Real.exp_pos _
  refine ⟨max Rh Rb,F*CH,lt_of_lt_of_le hRh (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have he := hH R ((le_max_left _ _).trans hR) s hs
  have hb := ((hB R ((le_max_right _ _).trans hR)).2 s hs).2.2
  rw [QNMResidueAllPositions.mode,slope_smul,norm_mul]
  exact (mul_le_mul hb he (norm_nonneg _) hF.le).trans_eq (by ring)

theorem target_bound {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) (X : ℝ) :
    ‖QNMResidueAllPositions.target s X‖≤1+PhysicalIncidenceN1.muBound a := by
  by_cases hx : 0<X
  · simp only [QNMResidueAllPositions.target,if_pos hx,Prod.norm_def,norm_one,norm_neg,max_self]
    have hp : 0<PhysicalIncidenceN1.muBound a := Real.exp_pos _
    linarith
  · simp only [QNMResidueAllPositions.target,if_neg hx,Prod.norm_def,max_self]
    exact (QNMResidueAllPositions.left_mode_bound hs).trans (by linarith)

/-- Both a uniform actual state bound and sharp slope bound, with all
constants/thresholds derived from frozen actual theorems. -/
theorem actual_mode_sharp_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : X≠0) :
    ∃R0 C M : ℝ,0<R0 ∧ 0<C ∧ 0<M ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖QNMResidueAllPositions.mode ell hell R s X‖≤M ∧
      ‖slopeDefect X (QNMResidueAllPositions.mode ell hell R s X)‖≤C/R := by
  obtain ⟨Rs,CS,hRs,hCS,hS⟩ := actual_mode_slope_ready ell hell ha hX
  obtain ⟨Ra,CA,_hRa,hCA,hA⟩ := QNMResidueAllPositions.actual_mode_disk_ready ell hell ha hX
  let F := PhysicalIncidenceN1.muBound a
  let M := 1+F+CA
  have hF : 0<F := Real.exp_pos _
  refine ⟨max Rs (max Ra 1),CS,M,lt_of_lt_of_le hRs (le_max_left _ _),hCS,by dsimp [M]; positivity,?_⟩
  intro R hR s hs
  have hrs := (le_max_left _ _).trans hR
  have hra := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hr1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have he := ((hA R hra).2 s hs).2
  have ht := target_bound hs X
  have hc : CA/sqrt R≤CA := div_le_self hCA.le (by simpa using sqrt_le_sqrt hr1)
  have hn := norm_sub_norm_le (QNMResidueAllPositions.mode ell hell R s X)
    (QNMResidueAllPositions.target s X)
  refine ⟨by dsimp [M]; linarith,hS R hrs s hs⟩

end RWZ.QNMParityTransfer
