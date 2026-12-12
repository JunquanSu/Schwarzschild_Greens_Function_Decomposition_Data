import RWZ.Parameter

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

noncomputable def clippedAngle (θ : ℝ) : ℝ := max 0 (min π θ)
noncomputable def clippedCircle (R θ : ℝ) : ℂ := upperCircle R (clippedAngle θ)

theorem clipped_angle_mem (θ : ℝ) : clippedAngle θ ∈ Icc 0 π := by
  unfold clippedAngle
  constructor
  · exact le_max_left _ _
  · exact max_le pi_pos.le (min_le_left _ _)

theorem clipped_angle_eq (θ : ℝ) (hθ : θ ∈ Icc 0 π) : clippedAngle θ = θ := by
  unfold clippedAngle
  rw [min_eq_right hθ.2,max_eq_right hθ.1]

theorem upper_circle_norm (R θ : ℝ) : ‖upperCircle R θ‖ = |R| := by
  unfold upperCircle
  simp [norm_mul,Complex.norm_exp]

theorem clipped_circle_im_nonneg {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    0 ≤ (clippedCircle R θ).im := by
  unfold clippedCircle upperCircle
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_add,
    Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,sub_zero,Real.exp_zero,add_zero]
  exact mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi (clipped_angle_mem θ).1 (clipped_angle_mem θ).2)

/-- Clipping only extends the parametrization outside the integration interval. -/
noncomputable def upperBornDensity (V : ℝ → ℝ) (R T x y θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I*clippedCircle R θ*T)*
    (∑' n, bornTerm V (clippedCircle R θ) y n x)*(Complex.I*clippedCircle R θ)

theorem fourier_norm (k : ℂ) (T : ℝ) :
    ‖Complex.exp (-Complex.I*k*T)‖ = Real.exp (k.im*T) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem upper_born_density_measurable {V : ℝ → ℝ} (hVm : Measurable V)
    (hV : Integrable V) {R : ℝ} (hR : 0 ≤ R) (hs : potentialMass V < 2*R)
    (T x y : ℝ) : Measurable (upperBornDensity V R T x y) := by
  have hc : Continuous (clippedCircle R) := by unfold clippedCircle upperCircle clippedAngle; fun_prop
  have hnorm (θ : ℝ) : ‖clippedCircle R θ‖ = R := by
    exact (upper_circle_norm _ _).trans (abs_of_nonneg hR)
  have hm := born_sum_parameter_measurable hVm hV hc.measurable
    (clipped_circle_im_nonneg hR) (fun θ => by rw [hnorm]; exact hs) x y
  unfold upperBornDensity
  apply Measurable.mul
  · exact (by fun_prop : Measurable (fun θ => Complex.exp (-Complex.I*clippedCircle R θ*T))).mul hm
  · fun_prop

/-- Pointwise actual Born-kernel contour estimate on the ENTIRE semicircle. -/
theorem upper_born_density_bound {V : ℝ → ℝ} (hV : Integrable V) {R : ℝ}
    (hR : 0 < R) (hQ : potentialMass V ≤ R) (T x y θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    ‖upperBornDensity V R T x y θ‖ ≤ Real.exp (-((|x-y|-T)*R)*sin θ) := by
  let k := clippedCircle R θ
  have hk : 0 ≤ k.im := clipped_circle_im_nonneg hR.le θ
  have hn : ‖k‖ = R := (upper_circle_norm _ _).trans (abs_of_pos hR)
  have hi : k.im = R*sin θ := by
    dsimp [k,clippedCircle,upperCircle]
    rw [clipped_angle_eq θ hθ]
    simp [Complex.mul_im,Complex.exp_im]
  have hs : potentialMass V < 2*‖k‖ := by rw [hn]; linarith
  have hden : 0 < 2*R-potentialMass V := by linarith
  have hb := (born_series_bound x y hk hV hs).2
  rw [hn] at hb
  unfold upperBornDensity
  change ‖Complex.exp (-Complex.I*k*T)*(∑' n, bornTerm V k y n x)*(Complex.I*k)‖ ≤ _
  rw [norm_mul,norm_mul,fourier_norm]
  simp only [norm_mul,Complex.norm_I,one_mul,hn]
  calc
    _ ≤ Real.exp (k.im*T)*(Real.exp (-k.im*|x-y|)/(2*R-potentialMass V))*R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hR.le
    _ = (R/(2*R-potentialMass V))*(Real.exp (k.im*T)*Real.exp (-k.im*|x-y|)) := by ring
    _ = (R/(2*R-potentialMass V))*Real.exp (-((|x-y|-T)*R)*sin θ) := by
      rw [←Real.exp_add,hi]
      congr 2
      ring
    _ ≤ Real.exp (-((|x-y|-T)*R)*sin θ) := by
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact (div_le_one hden).mpr (by linarith)

/-- Absolute upper arc disappearance for the constructed L1 Born kernel.
No WKB envelope, iterate measurability or contour-integrability premise occurs. -/
theorem upper_born_arc_vanishes {V : ℝ → ℝ} (hVm : Measurable V) (hV : Integrable V)
    (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, upperBornDensity V R T x y θ) atTop (𝓝 0) := by
  have he : ∀ᶠ R : ℝ in atTop, 0 < R ∧ potentialMass V ≤ R := by
    filter_upwards [eventually_gt_atTop (max 0 (potentialMass V))] with R hR
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hR, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR)⟩
  apply arc_tendsto_of_envelope (δ := |x-y|-T) (C := 1) (by linarith) zero_le_one
  · filter_upwards [he] with R hR
    have hm := upper_born_density_measurable hVm hV hR.1.le (by linarith [hR.2]) T x y
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 π).mono_fun
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    have hθ' : θ ∈ Icc 0 π := Ioc_subset_Icc_self (by simpa [uIoc_of_le pi_pos.le] using hθ)
    simp only [norm_one]
    apply (upper_born_density_bound hV hR.1 hR.2 T x y θ hθ').trans
    apply Real.exp_le_one_iff.mpr
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2
    have : 0 ≤ (|x-y|-T)*R := mul_nonneg (by linarith) hR.1.le
    nlinarith
  · filter_upwards [he] with R hR θ hθ
    simpa using upper_born_density_bound hV hR.1 hR.2 T x y θ hθ
theorem upper_born_absolute_arc_vanishes {V : ℝ → ℝ} (hVm : Measurable V) (hV : Integrable V)
    (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, ‖upperBornDensity V R T x y θ‖) atTop (𝓝 0) := by
  have he : ∀ᶠ R : ℝ in atTop, 0 < R ∧ potentialMass V ≤ R := by
    filter_upwards [eventually_gt_atTop (max 0 (potentialMass V))] with R hR
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hR, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR)⟩
  apply absolute_arc_tendsto_of_envelope (δ := |x-y|-T) (C := 1) (by linarith) zero_le_one
  · filter_upwards [he] with R hR
    have hm := upper_born_density_measurable hVm hV hR.1.le (by linarith [hR.2]) T x y
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 π).mono_fun
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    have hθ' : θ ∈ Icc 0 π := Ioc_subset_Icc_self (by simpa [uIoc_of_le pi_pos.le] using hθ)
    simp only [norm_one]
    apply (upper_born_density_bound hV hR.1 hR.2 T x y θ hθ').trans
    apply Real.exp_le_one_iff.mpr
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2
    have : 0 ≤ (|x-y|-T)*R := mul_nonneg (by linarith) hR.1.le
    nlinarith
  · filter_upwards [he] with R hR θ hθ
    simpa using upper_born_density_bound hV hR.1 hR.2 T x y θ hθ
end RWZ
