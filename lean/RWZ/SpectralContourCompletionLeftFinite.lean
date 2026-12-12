import RWZ.SpectralContourCompletionLeftSide

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

noncomputable def leftMixedOrigin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  leftOriginUpper (leftReflectedGerm p ell hell T X Y) ε+
    leftOriginLower (leftDirectIntegrand p ell hell T X Y) ε

noncomputable def leftMixedOuter (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y R : ℝ) : ℂ :=
  leftOuterUpper (leftReflectedGerm p ell hell T X Y) R+
    leftOuterLower (leftDirectIntegrand p ell hell T X Y) R

/-- The actual LEFT finite identity. Every lattice index 1..m occurs,
including low N and any vanishing/exceptional residue. Both inner paths
have ONE epsilon. No term is discarded at frequency zero. -/
theorem actual_left_mixed_finite_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {ε : ℝ} (hε : 0<ε) (hεq : ε<1/4)
    (hεR : ε<goodRadius m) :
    leftRealOutside (upperIntegrand p ell hell T X Y) ε (goodRadius m)+
      leftMixedOrigin p ell hell T X Y ε+leftMixedOuter p ell hell T X Y (goodRadius m)+
      (2*Real.pi:ℂ)*I*(∑N∈Finset.Icc 1 m,
        (Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)-
      (2*Real.pi:ℂ)*I*(∑N∈Finset.Icc 1 m,
        -((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))=0 := by
  let D := leftDirectIntegrand p ell hell T X Y
  let F := leftReflectedGerm p ell hell T X Y
  let R := goodRadius m
  have hp : 0<R := hε.trans hεR
  have hDL := actual_left_direct_side p ell hell T X Y
    (l:= -R) (r:= -ε) (b:= -R) (t:=0) (neg_le_neg hεR.le)
    (neg_nonpos.mpr hp.le) (Or.inl (neg_neg_of_pos hε))
  have hDR := actual_left_direct_side p ell hell T X Y
    (l:=ε) (r:=R) (b:= -R) (t:=0) hεR.le
    (neg_nonpos.mpr hp.le) (Or.inr hε)
  have hDC := actual_left_lower_center p ell hell T X Y m hε hεq hεR
  have hFL := actual_left_reflected_side p ell hell T X Y
    (l:= -R) (r:= -ε) (b:=0) (t:=R) (neg_le_neg hεR.le)
    hp.le (Or.inl (neg_neg_of_pos hε)) le_rfl
  have hFR := actual_left_reflected_side p ell hell T X Y
    (l:=ε) (r:=R) (b:=0) (t:=R) hεR.le hp.le (Or.inr hε) le_rfl
  have hFC := actual_left_upper_center p ell hell T X Y m hε hεq hεR
  have hd := left_lower_notch_period D hε hεR hDL.1 hDC.1 hDR.1
  have hf := left_upper_notch_period F hε hεR hFL.1 hFC.1 hFR.1
  rw [hDL.2,hDC.2,hDR.2,zero_add,add_zero] at hd
  rw [hFL.2,hFC.2,hFR.2,zero_add,add_zero] at hf
  have hreal : leftRealOutside D ε R+leftRealOutside F ε R=
      leftRealOutside (upperIntegrand p ell hell T X Y) ε R := by
    have hL := intervalIntegral.integral_add hDL.1.2.1 hFL.1.1
    have hR := intervalIntegral.integral_add hDR.1.2.1 hFR.1.1
    change (∫x in -R..-ε,D (point 1 x 0)+F (point 1 x 0))=_ at hL
    change (∫x in ε..R,D (point 1 x 0)+F (point 1 x 0))=_ at hR
    have heq (z : ℂ) : D z+F z=upperIntegrand p ell hell T X Y z := by dsimp [D,F,leftReflectedGerm];ring
    simp_rw [heq] at hL hR
    unfold leftRealOutside
    dsimp only [hEdge] at hL hR ⊢
    linear_combination -hL-hR
  unfold leftMixedOrigin leftMixedOuter
  linear_combination hd+hf-hreal

/-- Solving the finite Cauchy identity exposes the actual physical mode
signs and the EXTERNAL minus on the raw mixed origin. -/
theorem actual_left_mixed_finite_reconstruction (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {ε : ℝ} (hε : 0<ε) (hεq : ε<1/4)
    (hεR : ε<goodRadius m) :
    (leftRealOutside (upperIntegrand p ell hell T X Y) ε (goodRadius m)+
      leftMixedOuter p ell hell T X Y (goodRadius m))/(2*Real.pi:ℂ)=
      -(leftMixedOrigin p ell hell T X Y ε/(2*Real.pi:ℂ))+
      (∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y (-1) T)+
      (∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y 1 T) := by
  have he := actual_left_mixed_finite_identity p ell hell T X Y m hε hεq hεR
  have hn : (2*Real.pi:ℂ)≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  apply (div_eq_iff hn).mpr
  have hlow : (∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y (-1) T)=
      -I*(∑N∈Finset.Icc 1 m,(Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro N hN
    have hh := (actual_left_lattice_mode_signs p ell hell T X Y N).1
    exact hh.symm
  have hupp : (∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y 1 T)=
      I*(∑N∈Finset.Icc 1 m,-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro N hN
    have hh := (actual_left_lattice_mode_signs p ell hell T X Y N).2
    exact hh.symm
  rw [hlow,hupp]
  have hcancel : leftMixedOrigin p ell hell T X Y ε/(2*Real.pi:ℂ)*(2*Real.pi:ℂ)=leftMixedOrigin p ell hell T X Y ε := div_mul_cancel₀ _ hn
  linear_combination he+hcancel

end RWZ.SpectralContourCompletion
