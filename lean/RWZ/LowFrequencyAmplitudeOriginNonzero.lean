import RWZ.LowFrequencyAmplitudeOriginZeroODE
import RWZ.LowFrequencyAmplitudeOriginLine

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_two_linear_lipschitz {a b : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    LipschitzWith ⟨B,hB⟩ (fun q : RadialState => (a*q.2,b*q.1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm,Prod.mk_sub_mk,Prod.norm_def,NNReal.coe_mk]
  rw [←mul_sub,←mul_sub,norm_mul,norm_mul]
  exact max_le (mul_le_mul ha (le_max_right _ _) (norm_nonneg _) hB)
    (mul_le_mul hb (le_max_left _ _) (norm_nonneg _) hB)

theorem low_frequency_amplitude_two_linear_zero {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    {f : ℝ → RadialState} (hc : Continuous f)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (a t*(f t).2,b t*(f t).1) t)
    (hf : f 0=0) {T : ℝ} (hT : 0 ≤ T) : f T=0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).bddAbove_image (ha.norm.max hb.norm).continuousOn
  let C := max B 0
  let v := fun t : ℝ => fun q : RadialState => (a t*q.2,b t*q.1)
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith ⟨C,le_max_right B 0⟩ (v t) univ := by
    intro t ht
    have h := hB ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
    exact (low_frequency_amplitude_two_linear_lipschitz (le_max_right B 0)
      ((le_max_left _ _).trans (h.trans (le_max_left B 0)))
      ((le_max_right _ _).trans (h.trans (le_max_left B 0)))).lipschitzOnWith
  have he := ODE_solution_unique_of_mem_Icc_right (v:=v) hv hc.continuousOn
    (fun t ht => (hd t ht.1).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (0:RadialState)) (Icc 0 T))
    (fun t _ => by simpa [v] using (hasDerivAt_const t (0:RadialState)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hf
  exact he ⟨hT,le_rfl⟩

/-- The derived ACTUAL NIA zero anchor cannot vanish. The zero-frequency
Volterra profile satisfies a derived linear ODE and retains its unit at
vertical infinity. Neither nonzero matching nor an amplitude is assumed. -/
theorem low_frequency_amplitude_actual_origin_anchor_nonzero (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) : lowFrequencyAmplitudeOriginAnchor ell σ ≠ 0 := by
  let M := lowFrequencyAmplitudeVerticalM ell 0 1 σ
  let E := lowFrequencyAmplitudeZeroExtension ell 1 σ
  let G := lowFrequencyAmplitudeVerticalZeroG ell 1 σ
  let R := lowFrequencyAmplitudeVerticalR ell 0 1 σ
  have hn (t : ℝ) : M t ≠ 0 := low_frequency_amplitude_vertical_M_zero_nonzero ell (by norm_num) t
  have hMc : Continuous M := low_frequency_amplitude_vertical_M_continuous ell 0 (by norm_num)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun t =>
    (low_frequency_amplitude_zero_extension_derivative ell hell (by norm_num) hσ t).continuousAt)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun t =>
    (low_frequency_amplitude_continuous_tail_derivative
      (low_frequency_amplitude_zero_density_continuous ell hell (by norm_num) hσ)
      (low_frequency_amplitude_zero_density_integrable ell hell (by norm_num) hσ) t).continuousAt)
  have hRc : Continuous R := low_frequency_amplitude_vertical_zero_R_continuous ell (by norm_num)
  let f := fun t : ℝ => (E t,G t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (((M t)^2)⁻¹*(f t).2,(-R t*(M t)^2)*(f t).1) t := by
    have hE := low_frequency_amplitude_zero_extension_derivative ell hell (A:=1) (by norm_num) hσ t
    have hG := low_frequency_amplitude_zero_G_derivative ell hell (A:=1) (by norm_num) hσ ht
    apply (hE.prodMk hG).congr_deriv
    apply Prod.ext
    · change G t/(M t)^2=((M t)^2)⁻¹*G t
      ring
    · rfl
  intro hz
  have hval := congrArg Prod.fst hz
  have hfirst := congrArg Prod.snd hz
  change lowFrequencyAmplitudeVerticalZeroProfile ell 1 σ 0=0 at hval
  change lowFrequencyAmplitudeVerticalZeroFirst ell 1 σ 0=0 at hfirst
  have hE0 : lowFrequencyAmplitudeVerticalZeroRatio ell 1 σ 0=0 :=
    (mul_eq_zero.mp hval).resolve_left (hn 0)
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  dsimp only [lowFrequencyAmplitudeVerticalZeroFirst] at hfirst
  rw [hval,zero_mul,add_zero] at hfirst
  change G 0/speed σ/M 0=0 at hfirst
  have hG0 : G 0=0 := by
    have h := congrArg (fun z : ℂ => z*M 0*speed σ) hfirst
    simpa only [div_mul_cancel₀ _ (hn 0),div_mul_cancel₀ _ hv,zero_mul] using h
  have hf : f 0=0 := by
    apply Prod.ext
    · exact (low_frequency_amplitude_zero_extension_eq ell hell (by norm_num) hσ (t:=0) le_rfl).trans hE0
    · exact hG0
  have hzE (t : ℝ) (ht : 0 ≤ t) : lowFrequencyAmplitudeVerticalZeroRatio ell 1 σ t=0 := by
    have h := low_frequency_amplitude_two_linear_zero
      ((hMc.pow 2).inv₀ (fun t => pow_ne_zero 2 (hn t))) ((hRc.neg).mul (hMc.pow 2))
      (hEc.prodMk hGc) hd hf ht
    exact (low_frequency_amplitude_zero_extension_eq ell hell (by norm_num) hσ ht).symm.trans (congrArg Prod.fst h)
  have hzero : Tendsto (lowFrequencyAmplitudeVerticalZeroRatio ell 1 σ) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hzE t ht).symm
  have hbad := tendsto_nhds_unique (low_frequency_amplitude_zero_ratio_unit ell hell (by norm_num) hσ) hzero
  norm_num at hbad

end RWZ
