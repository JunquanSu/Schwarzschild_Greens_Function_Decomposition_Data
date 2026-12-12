import RWZ.HorizonPeriodLeadingFrame

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_period_leading_free_apply (s : ℂ) (t : ℝ) (v : RadialState) :
    horizonCriticalOuterLegFree s t v=
      (Complex.exp (Complex.I*s*(t:ℂ))*(v.1+v.2)/2+
         Complex.exp (-(Complex.I*s)*(t:ℂ))*(v.1-v.2)/2,
       Complex.exp (Complex.I*s*(t:ℂ))*(v.1+v.2)/2-
         Complex.exp (-(Complex.I*s)*(t:ℂ))*(v.1-v.2)/2) := by
  simp [horizonCriticalOuterLegFree]
  constructor <;> ring

theorem horizon_period_leading_frame_shift (s X : ℂ) (t : ℝ) :
    (horizonCriticalOuterLegFree s t).comp (horizonPeriodLeadingFrame s X)=
      horizonPeriodLeadingFrame s (X+Complex.I*(t:ℂ)) := by
  have he1 : Complex.exp (s*(X+Complex.I*(t:ℂ)))=
      Complex.exp (s*X)*Complex.exp (Complex.I*s*(t:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  have he2 : Complex.exp (-s*(X+Complex.I*(t:ℂ)))=
      Complex.exp (-s*X)*Complex.exp (-(Complex.I*s)*(t:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,horizon_period_leading_free_apply,
    horizon_period_leading_frame_apply,he1,he2]
  apply Prod.ext <;> dsimp only <;> ring

theorem horizon_period_leading_free_dictionary (s X : ℂ) (t : ℝ) :
    horizonCriticalOuterLegFree s t=
      (horizonPeriodLeadingFrame s (X+Complex.I*(t:ℂ))).comp
        (horizonPeriodLeadingInverse s X) := by
  rw [←horizon_period_leading_frame_shift,ContinuousLinearMap.comp_assoc,
    horizon_period_leading_inverse_right,ContinuousLinearMap.comp_id]

theorem horizon_period_leading_free_norm {s : ℂ} {a T : ℝ}
    (ha : 0≤a) (hs : |s.im|≤a) (hT : 0≤T) (hTπ : T≤Real.pi) :
    ‖horizonCriticalOuterLegFree s T‖≤2*Real.exp (a*Real.pi) := by
  have hcol (σ : ℂ) (hσ : σ=1 ∨ σ=-1) :
      ‖horizonCriticalOuterLegFree s T (1,σ)‖≤Real.exp (a*Real.pi) := by
    have hk : |(σ*(Complex.I*s)).re|≤a := by
      rcases hσ with rfl | rfl <;> simpa [Complex.mul_re,abs_neg] using hs
    have he := ExteriorMatchingEndpoint.free_phase_bound ha hk hT hTπ
    have hn : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [horizon_critical_outer_leg_free_column s σ T hσ,Prod.norm_def,norm_mul,hn,one_mul,max_self]
    exact he
  exact horizon_critical_outer_leg_opnorm_from_columns _ (Real.exp_pos _).le
    (hcol 1 (Or.inl rfl)) (hcol (-1) (Or.inr rfl))

/-- A concrete two-by-two norm estimate for the physical anchor frame;
this is uniform conditioning, not only its nonzero determinant. -/
theorem horizon_period_leading_frame_norm {s X : ℂ} {A : ℝ}
    (hA : 0≤A) (hp : ‖Complex.exp (s*X)‖≤A) (hm : ‖Complex.exp (-s*X)‖≤A) :
    ‖horizonPeriodLeadingFrame s X‖≤2*A ∧ ‖horizonPeriodLeadingInverse s X‖≤A := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [horizon_period_leading_frame_apply,Prod.norm_def]
    have hb : ‖Complex.exp (s*X)*v.1‖+‖Complex.exp (-s*X)*v.2‖≤2*A*‖v‖ := by
      simp only [norm_mul]
      have h1 := mul_le_mul hp (norm_fst_le v) (norm_nonneg _) hA
      have h2 := mul_le_mul hm (norm_snd_le v) (norm_nonneg _) hA
      linarith
    exact max_le ((norm_add_le _ _).trans hb) ((norm_sub_le _ _).trans hb)
  · apply ContinuousLinearMap.opNorm_le_bound _ hA
    intro v
    rw [horizon_period_leading_inverse_apply,Prod.norm_def]
    have hsum : ‖v.1+v.2‖≤2*‖v‖ := by
      have he := (norm_add_le v.1 v.2).trans (add_le_add (norm_fst_le v) (norm_snd_le v))
      linarith
    have hsub : ‖v.1-v.2‖≤2*‖v‖ := by
      have he := (norm_sub_le v.1 v.2).trans (add_le_add (norm_fst_le v) (norm_snd_le v))
      linarith
    apply max_le
    · rw [norm_div,norm_mul,Complex.norm_ofNat]
      have he := mul_le_mul hm hsum (norm_nonneg _) hA
      linarith
    · rw [norm_div,norm_mul,Complex.norm_ofNat]
      have he := mul_le_mul hp hsub (norm_nonneg _) hA
      linarith

end RWZ
