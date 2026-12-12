import RWZ.NIAHighFrequencyEarlierBounds

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem earlier_scaled_remainder {n x d C : ℝ} {r : ℂ}
    (hn : 0<n) (hd : 0<d) (hC : 0≤C) (hx : x∈Icc (0:ℝ) 1)
    (hr : ‖r‖≤C/((n+x)*Real.sqrt (n+x))*Real.exp (d*(n+x))) :
    ‖((n*Real.exp (-d*n):ℝ):ℂ)*r‖≤C*Real.exp d/Real.sqrt n := by
  have he : Real.exp (-d*n)*Real.exp (d*(n+x))=Real.exp (d*x) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hn (Real.exp_pos _))]
  calc
    _≤n*Real.exp (-d*n)*(C/((n+x)*Real.sqrt (n+x))*Real.exp (d*(n+x))) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _=C*(Real.exp (-d*n)*Real.exp (d*(n+x)))*(n/((n+x)*Real.sqrt (n+x))) := by ring
    _=C*Real.exp (d*x)*(n/((n+x)*Real.sqrt (n+x))) := by rw [he]
    _≤C*Real.exp d*(1/Real.sqrt n) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hx.2,hd])) hC)
        (earlier_inverse_sqrt_ratio hn hx.1)
        (div_nonneg hn.le (mul_nonneg (by linarith only [hn,hx.1]) (Real.sqrt_nonneg _)))
        (mul_nonneg hC (Real.exp_pos _).le)
    _=_ := by ring

/-- Actual scaled-density error on moving subwindows. The large spatial
growth is removed EXACTLY before applying the uniform physical remainder.
No actual-density asymptotic premise is supplied by the caller. -/
theorem actual_rw_earlier_scaled_error (ell : ℕ) (hell : 2≤ell)
    {X Y d : ℝ} (hX : X≠0) (hY : Y≠0) (hd : 0<d) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ N : ℕ, ν0≤(N:ℝ) → ∀ x : ℝ, x∈Icc (0:ℝ) 1 →
      ‖earlierScale d N*actualTimeDensity .axial ell hell ((N:ℝ)+x) X Y (spatialBudget X Y-d)-
        ((Real.exp (d*x)*signedCoefficient .axial (dominantChannel X Y) (2*Real.pi*x):ℝ):ℂ)‖≤
      C*Real.exp d/Real.sqrt (N:ℝ)+Real.exp d/(Real.pi*(N:ℝ)) := by
  obtain ⟨νr,C,hνr,hC,hr⟩ := actual_rw_density_rate ell hell hX hY
  refine ⟨max νr 1,C,hνr.trans_le (le_max_left _ _),hC,?_⟩
  intro N hN x hx
  have hN1 : 1≤(N:ℝ) := (le_max_right _ _).trans hN
  have hNp : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  have hνr' : νr≤(N:ℝ)+x := ((le_max_left _ _).trans hN).trans (by linarith only [hx.1])
  have he := hr ((N:ℝ)+x) hνr' (spatialBudget X Y-d)
  rw [show -((N:ℝ)+x)*(spatialBudget X Y-d-spatialBudget X Y)=d*((N:ℝ)+x) by ring] at he
  have hsmall := earlier_scaled_remainder hNp hd hC.le hx he
  change ‖earlierScale d N*(actualTimeDensity .axial ell hell ((N:ℝ)+x) X Y (spatialBudget X Y-d)-
    dominantTimeModel .axial ((N:ℝ)+x) X Y (spatialBudget X Y-d))‖≤_ at hsmall
  rw [mul_sub] at hsmall
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (earlierScale d N*dominantTimeModel .axial ((N:ℝ)+x) X Y (spatialBudget X Y-d)) _).trans
    (add_le_add hsmall (earlier_model_scaled_error .axial N X Y hNp hd hx))

end RWZ.NIAHighFrequency
