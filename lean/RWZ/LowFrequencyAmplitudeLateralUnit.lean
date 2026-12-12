import RWZ.LowFrequencyAmplitudeLateralActual

namespace RWZ
open Set Filter Finset Polynomial ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_envelope_complex_finite (ell : ℕ) (s r : ℂ) (hr : r ≠ 0) :
    lowFrequencyAmplitudeEnvelope ell s r =
      ∑ j ∈ range (ell+1), ((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j/r^(ell-j) := by
  dsimp [lowFrequencyAmplitudeEnvelope,lowFrequencyAmplitudeComplexPolynomial]
  rw [eval_map,eval₂_eq_sum_range,low_frequency_amplitude_polynomial_degree,sum_div]
  apply sum_congr rfl
  intro j hj
  have hjl : j ≤ ell := by have := mem_range.mp hj; omega
  rw [mul_pow,show r^ell=r^j*r^(ell-j) by rw [←pow_add,Nat.add_sub_of_le hjl]]
  field_simp [hr]
  ring

theorem low_frequency_amplitude_envelope_complex_infinity (ell : ℕ) (s : ℂ)
    {α : Type*} {l : Filter α} {r : α → ℂ} (hr : ∀ a, r a ≠ 0)
    (ht : Tendsto (fun a => ‖r a‖) l atTop) :
    Tendsto (fun a => lowFrequencyAmplitudeEnvelope ell s (r a)) l (𝓝 (s^ell)) := by
  have hc (j : ℕ) (hj : j ∈ range (ell+1)) :
      Tendsto (fun a => ((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j/(r a)^(ell-j)) l
        (𝓝 (if j=ell then s^ell else 0)) := by
    by_cases he : j=ell
    · subst j
      simpa only [low_frequency_amplitude_coeff_top,Nat.sub_self,pow_zero,Complex.ofReal_one,one_mul,div_one,ite_true]
        using (tendsto_const_nhds (x:=s^ell) : Tendsto (fun _ : α => s^ell) l (𝓝 (s^ell)))
    · have hn : ell-j ≠ 0 := by have := mem_range.mp hj; omega
      have hi : Tendsto (fun a => ((r a)^(ell-j))⁻¹) l (𝓝 (0:ℂ)) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simpa only [norm_inv,norm_pow] using
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hn).comp ht)
      simpa only [div_eq_mul_inv,mul_zero,if_neg he] using hi.const_mul
        (((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j)
  have h := tendsto_finset_sum (range (ell+1)) hc
  have hs : (∑ j ∈ Finset.range (ell+1), if j=ell then s^ell else 0)=s^ell := by simp
  rw [hs] at h
  apply h.congr'
  exact Eventually.of_forall (fun a => (low_frequency_amplitude_envelope_complex_finite ell s (r a) (hr a)).symm)

theorem low_frequency_amplitude_actual_ray_rho_norm {A σ : ℝ} (hA : 0 < A)
    (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖) atTop atTop := by
  have hb (t : ℝ) : t-Real.pi ≤ ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖ := by
    let Z := exteriorRayPoint A 0 σ t
    have hZ : Z ∈ exteriorAnalyticDomain := Or.inl (by simpa [Z,exteriorRightHalfPlane,exterior_ray_re] using hA)
    have he := congrArg Complex.im (exterior_analytic_inverse Z hZ).2
    simp only [exteriorComplexTortoise,Complex.add_im,Complex.log_im] at he
    have ha := Complex.abs_arg_le_pi (exteriorAnalyticRho Z-1)
    have hi := Complex.abs_im_le_norm (exteriorAnalyticRho Z)
    have him : Z.im=σ*t := by simp [Z,exteriorRayPoint]
    rw [him] at he
    rcases hσ with rfl|rfl <;> nlinarith [le_abs_self (exteriorAnalyticRho Z).im,
      neg_abs_le (exteriorAnalyticRho Z).im,le_abs_self (Complex.arg (exteriorAnalyticRho Z-1)),
      neg_abs_le (Complex.arg (exteriorAnalyticRho Z-1))]
  have h : Tendsto (fun t : ℝ => t+(-Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-Real.pi) tendsto_id
  exact tendsto_atTop_mono (fun t => by simpa [sub_eq_add_neg] using hb t) h

/-- Actual ratio unit on the vertical comparison ray, including actual
NIA frequencies s=-nu on either bank. This is a fixed-frequency spatial
endpoint, not the missing nu->0 lateral matching limit. -/
theorem low_frequency_amplitude_actual_lateral_ratio_unit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun t : ℝ => lowFrequencyAmplitudeSheetActualRatio ell σ s (exteriorRayPoint A 0 σ t))
      atTop (𝓝 1) := by
  have hr (t : ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ t) ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA))).1
  have he := low_frequency_amplitude_envelope_complex_infinity ell s hr
    (low_frequency_amplitude_actual_ray_rho_norm hA hσ)
  have hu := (outgoing_unit_rows .axial ell hell hA hσ hs hd).1
  have h := (hu.const_mul (s^ell)).div he (pow_ne_zero ell hs)
  simp only [mul_one,div_self (pow_ne_zero ell hs)] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    change s^ell*(outgoingJost .axial ell A σ s t/Complex.exp (-s*exteriorRayPoint A 0 σ t))/
      lowFrequencyAmplitudeEnvelope ell s (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) = _
    rw [←spatial_jost_ray]
    dsimp [lowFrequencyAmplitudeSheetActualRatio,lowFrequencyAmplitudeSheetReference]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring)

end RWZ
