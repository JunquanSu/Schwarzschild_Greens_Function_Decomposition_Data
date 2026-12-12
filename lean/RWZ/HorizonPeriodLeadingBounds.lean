import RWZ.HorizonPeriodLeadingFree

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_period_leading_anchor_phase {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : horizonCriticalOuterLegCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖Complex.exp (s*(-(1/(R:ℂ))))‖≤Real.exp 2 ∧
      ‖Complex.exp (-s*(-(1/(R:ℂ))))‖≤Real.exp 2 := by
  have hR1 := (horizon_critical_outer_leg_disk ha hR hs).1
  have hRp : 0<R := by linarith
  have hnorm : ‖s‖≤2*R := by
    have ht := norm_sub_le (s+(R:ℂ)) (R:ℂ)
    simp only [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRp] at ht
    unfold horizonCriticalOuterLegCutoff at hR
    linarith
  have hn : ‖s*(-(1/(R:ℂ)))‖≤2 := by
    simp only [norm_mul,norm_neg,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRp]
    simpa only [mul_one_div] using (div_le_iff₀ hRp).mpr hnorm
  constructor
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hn)
  · rw [Complex.norm_exp]
    have he : -s*(-(1/(R:ℂ)))=-(s*(-(1/(R:ℂ)))) := by ring
    rw [he]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hn))

theorem horizon_period_leading_anchor_conditioning {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : horizonCriticalOuterLegCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonPeriodLeadingFrame s (-(1/(R:ℂ)))‖≤2*Real.exp 2 ∧
      ‖horizonPeriodLeadingInverse s (-(1/(R:ℂ)))‖≤Real.exp 2 := by
  obtain ⟨hp,hm⟩ := horizon_period_leading_anchor_phase ha hR hs
  exact horizon_period_leading_frame_norm (Real.exp_pos _).le hp hm

/-- Three actual factors are compared by an exact telescoping identity.
The physical consumer must supply derived errors for each factor. -/
theorem horizon_period_leading_product_error
    (A B C F G : RadialState →L[ℂ] RadialState) {ε c d l m : ℝ}
    (hε : 0≤ε) (hε1 : ε≤1) (hc : 0≤c) (hd : 0≤d) (hl : 0≤l) (hm : 0≤m)
    (hA : ‖A-F‖≤c*ε) (hC : ‖C-F‖≤c*ε) (hB : ‖B-G‖≤d*ε)
    (hF : ‖F‖≤l) (hG : ‖G‖≤m) :
    ‖A.comp (B.comp C)-F.comp (G.comp F)‖≤
      (c*(m+d)*(l+c)+l*d*(l+c)+l*m*c)*ε := by
  have hCn : ‖C‖≤l+c := by
    calc
      _ = ‖(C-F)+F‖ := by congr 1; abel
      _ ≤ ‖C-F‖+‖F‖ := norm_add_le _ _
      _ ≤ c*ε+l := add_le_add hC hF
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hε1 hc]
  have hBn : ‖B‖≤m+d := by
    calc
      _ = ‖(B-G)+G‖ := by congr 1; abel
      _ ≤ ‖B-G‖+‖G‖ := norm_add_le _ _
      _ ≤ d*ε+m := add_le_add hB hG
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hε1 hd]
  have he : A.comp (B.comp C)-F.comp (G.comp F)=
      (A-F).comp (B.comp C)+F.comp ((B-G).comp C)+F.comp (G.comp (C-F)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub,map_add]
    abel
  have hn1 : ‖(A-F).comp (B.comp C)‖≤c*ε*((m+d)*(l+c)) := by
    have hb := (ContinuousLinearMap.opNorm_comp_le B C).trans
      (mul_le_mul hBn hCn (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA hb (norm_nonneg _) (by positivity))
  have hn2 : ‖F.comp ((B-G).comp C)‖≤l*(d*ε*(l+c)) := by
    have hb := (ContinuousLinearMap.opNorm_comp_le (B-G) C).trans
      (mul_le_mul hB hCn (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hF hb (norm_nonneg _) hl)
  have hn3 : ‖F.comp (G.comp (C-F))‖≤l*(m*(c*ε)) := by
    have hb := (ContinuousLinearMap.opNorm_comp_le G (C-F)).trans
      (mul_le_mul hG hC (norm_nonneg _) hm)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hF hb (norm_nonneg _) hl)
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hn1 hn2)) hn3)).trans_eq (by ring)

end RWZ
