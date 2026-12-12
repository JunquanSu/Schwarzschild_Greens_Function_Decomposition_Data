import RWZ.GreenKernelIdentification
import RWZ.UpperBornArc

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The actual normalized Jost quotient on the proved upper construction
domain. Its zero extension is used only to totalize the arc parametrization;
the open upper semicircle lies in the actual quotient domain at large R. -/
noncomputable def upperUnitJostGreen {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (k : ℂ) (x y : ℝ) : ℂ := by
  classical
  exact if h : 0 < k.im ∧ potentialMass V < ‖k‖ then
    GreenKernel.unitKernel (z := -Complex.I*k)
      (by simpa [Complex.mul_re] using h.1) hV hVc
      (by simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using h.2) x y
    else 0

theorem upper_unit_jost_green_eq_born {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {k : ℂ} (hk : 0 < k.im) (hQ : potentialMass V < ‖k‖) (x y : ℝ) :
    upperUnitJostGreen hV hVc k x y = ∑' n, bornTerm V k y n x := by
  unfold upperUnitJostGreen
  rw [dif_pos ⟨hk,hQ⟩,GreenKernel.unitKernel_eq_born]
  rw [show Complex.I*(-Complex.I*k) = k by
    simp only [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]]

noncomputable def upperJostDensity {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (R T x y θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I*clippedCircle R θ*T)*
    upperUnitJostGreen hV hVc (clippedCircle R θ) x y*(Complex.I*clippedCircle R θ)

/-- Equality is proved for the genuine Jost quotient at every interior arc
point. No physical estimate or Born-identification premise is an input. -/
theorem upper_jost_density_eq_born {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y θ : ℝ)
    (hθ : θ ∈ Ioo 0 π) :
    upperJostDensity hV hVc R T x y θ = upperBornDensity V R T x y θ := by
  have him : (clippedCircle R θ).im = R*Real.sin θ := by
    dsimp [clippedCircle,upperCircle]
    rw [clipped_angle_eq θ ⟨hθ.1.le,hθ.2.le⟩]
    simp [Complex.mul_im,Complex.exp_im]
  have hk : 0 < (clippedCircle R θ).im := by
    rw [him]
    exact mul_pos hR (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hn : ‖clippedCircle R θ‖ = R :=
    (upper_circle_norm R (clippedAngle θ)).trans (abs_of_pos hR)
  unfold upperJostDensity upperBornDensity
  rw [upper_unit_jost_green_eq_born hV hVc hk (by rwa [hn])]

theorem upper_jost_density_ae_eq_born {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y : ℝ) :
    ∀ᵐ θ : ℝ, θ ∈ uIoc 0 π →
      upperJostDensity hV hVc R T x y θ = upperBornDensity V R T x y θ := by
  have he : ∀ᵐ θ : ℝ, θ ≠ π := by rw [ae_iff]; simp
  filter_upwards [he] with θ hθπ
  intro hθ
  rw [uIoc_of_le pi_pos.le] at hθ
  exact upper_jost_density_eq_born hV hVc hR hQ T x y θ
    ⟨hθ.1,lt_of_le_of_ne hθ.2 hθπ⟩

theorem upper_jost_arc_eq_born {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y : ℝ) :
    (∫ θ in (0:ℝ)..π, upperJostDensity hV hVc R T x y θ) =
      ∫ θ in (0:ℝ)..π, upperBornDensity V R T x y θ :=
  intervalIntegral.integral_congr_ae (upper_jost_density_ae_eq_born hV hVc hR hQ T x y)

theorem upper_jost_absolute_arc_eq_born {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y : ℝ) :
    (∫ θ in (0:ℝ)..π, ‖upperJostDensity hV hVc R T x y θ‖) =
      ∫ θ in (0:ℝ)..π, ‖upperBornDensity V R T x y θ‖ := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [upper_jost_density_ae_eq_born hV hVc hR hQ T x y] with θ hθ
  intro hm
  rw [hθ hm]

theorem upper_jost_density_intervalIntegrable {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y : ℝ) (hT : T ≤ |x-y|) :
    IntervalIntegrable (upperJostDensity hV hVc R T x y) volume 0 π := by
  have hm := upper_born_density_measurable hVc.measurable hV hR.le (by linarith : potentialMass V < 2*R) T x y
  have hi : IntervalIntegrable (upperBornDensity V R T x y) volume 0 π := by
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 π).mono_fun
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    have ht : θ ∈ Icc 0 π := Ioc_subset_Icc_self (by simpa [uIoc_of_le pi_pos.le] using hθ)
    simp only [norm_one]
    apply (upper_born_density_bound hV hR hQ.le T x y θ ht).trans
    apply Real.exp_le_one_iff.mpr
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hp : 0 ≤ (|x-y|-T)*R := mul_nonneg (by linarith) hR.le
    nlinarith
  apply hi.congr
  change ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 π),
    upperBornDensity V R T x y θ = upperJostDensity hV hVc R T x y θ
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [upper_jost_density_ae_eq_born hV hVc hR hQ T x y] with θ hθ
  intro ht
  exact (hθ ht).symm

/-- The source's integrated Jordan estimate for the actual Jost quotient,
with a fully explicit bound and no unproved physical envelope. -/
theorem upper_jost_absolute_arc_bound {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {R : ℝ} (hR : 0 < R) (hQ : potentialMass V < R) (T x y : ℝ) (hT : T < |x-y|) :
    (∫ θ in (0:ℝ)..π, ‖upperJostDensity hV hVc R T x y θ‖) ≤
      π/((|x-y|-T)*R) := by
  have hi := upper_jost_density_intervalIntegrable hV hVc hR hQ T x y hT.le
  have hb : IntervalIntegrable (upperBornDensity V R T x y) volume 0 π := by
    apply hi.congr
    change ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 π),
      upperJostDensity hV hVc R T x y θ = upperBornDensity V R T x y θ
    exact (ae_restrict_iff' measurableSet_uIoc).mpr (upper_jost_density_ae_eq_born hV hVc hR hQ T x y)
  rw [upper_jost_absolute_arc_eq_born hV hVc hR hQ]
  calc
    _ ≤ ∫ θ in (0:ℝ)..π, Real.exp (-((|x-y|-T)*R)*Real.sin θ) := by
      apply intervalIntegral.integral_mono_on pi_pos.le hb.norm
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro θ hθ
      exact upper_born_density_bound hV hR hQ.le T x y θ hθ
    _ ≤ _ := jordan_bound _ (mul_pos (by linarith) hR)

/-- Full actual-Jost upper arc closure for a continuous L1 potential. -/
theorem upper_jost_absolute_arc_vanishes {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, ‖upperJostDensity hV hVc R T x y θ‖)
      atTop (𝓝 0) := by
  apply (upper_born_absolute_arc_vanishes hVc.measurable hV T x y hT).congr'
  filter_upwards [eventually_gt_atTop (max 0 (potentialMass V))] with R hR
  have hp := lt_of_le_of_lt (le_max_left _ _) hR
  have hq := lt_of_le_of_lt (le_max_right _ _) hR
  exact (upper_jost_absolute_arc_eq_born hV hVc hp hq T x y).symm

theorem physical_jost_upper_arc (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π,
      ‖upperJostDensity (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 R T x y θ‖) atTop (𝓝 0) :=
  upper_jost_absolute_arc_vanishes _ _ T x y hT

end RWZ
