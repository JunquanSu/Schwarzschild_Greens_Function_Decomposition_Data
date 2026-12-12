import RWZ.HorizonLeftReflection

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLeftDirectDensity (d : PhysicalHorizonExpansion)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (horizonLeftCircle n θ*(T:ℂ))*
    horizonDirectSplit d (horizonLeftCircle n θ) X Y*(-horizonLeftCircle n θ)

theorem horizon_left_direct_density_split (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (n : ℕ) (hQ : potentialMass d.V < (n:ℝ)/2+1/8) (T X Y θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    horizonLeftDirectDensity d n T X Y θ =
      upperJostDensity hVi d.continuous ((n:ℝ)/2+1/8) T X Y θ-
        horizonLeftReflectedDensity d n T X Y θ := by
  let s := horizonLeftCircle n θ
  have hs : s ∈ complexHorizonDomain d.V :=
    ⟨horizon_left_circle_positive n θ hθ,by rw [horizon_left_circle_norm]; exact hQ⟩
  have href := horizon_upper_reflected_eq_full_sub_direct d hVi hs
    (horizon_left_circle_nonresonant n θ).2 X Y
  have hk : clippedCircle ((n:ℝ)/2+1/8) θ = Complex.I*s := by
    dsimp [s,horizonLeftCircle]
    simp [←mul_assoc]
  unfold horizonLeftDirectDensity horizonLeftReflectedDensity upperJostDensity
  rw [hk]
  have he : -Complex.I*(Complex.I*s) = s := by simp [←mul_assoc]
  have hj : Complex.I*(Complex.I*s) = -s := by simp [←mul_assoc]
  rw [he,hj]
  change Complex.exp (s*(T:ℂ))*horizonDirectSplit d s X Y*(-s) =
    Complex.exp (s*(T:ℂ))*upperUnitJostGreen hVi d.continuous (Complex.I*s) X Y*(-s)-
    Complex.exp (s*(T:ℂ))*horizonUpperReflectedSplit d s X Y*(-s)
  rw [href]
  ring

theorem horizon_left_direct_density_ae_split (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (n : ℕ) (hQ : potentialMass d.V < (n:ℝ)/2+1/8) (T X Y : ℝ) :
    (horizonLeftDirectDensity d n T X Y) =ᵐ[volume.restrict (uIoc 0 π)]
      (fun θ => upperJostDensity hVi d.continuous ((n:ℝ)/2+1/8) T X Y θ-
        horizonLeftReflectedDensity d n T X Y θ) := by
  change ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 π), horizonLeftDirectDensity d n T X Y θ =
    upperJostDensity hVi d.continuous ((n:ℝ)/2+1/8) T X Y θ-horizonLeftReflectedDensity d n T X Y θ
  rw [ae_restrict_iff' measurableSet_uIoc]
  have he : ∀ᵐ θ : ℝ, θ ≠ π := by rw [ae_iff]; simp
  filter_upwards [he] with θ hθπ
  intro ht
  rw [uIoc_of_le pi_pos.le] at ht
  exact horizon_left_direct_density_split d hVi n hQ T X Y θ ⟨ht.1,lt_of_le_of_ne ht.2 hθπ⟩

theorem horizon_left_direct_integral_split (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (n : ℕ) (hQ : potentialMass d.V < (n:ℝ)/2+1/8) (T X Y : ℝ)
    (hT : T ≤ |X-Y|) (hr : IntervalIntegrable (horizonLeftReflectedDensity d n T X Y) volume 0 π) :
    (∫ θ in (0:ℝ)..π, horizonLeftDirectDensity d n T X Y θ) =
      (∫ θ in (0:ℝ)..π, upperJostDensity hVi d.continuous ((n:ℝ)/2+1/8) T X Y θ)-
        ∫ θ in (0:ℝ)..π, horizonLeftReflectedDensity d n T X Y θ := by
  rw [intervalIntegral.integral_congr_ae_restrict (horizon_left_direct_density_ae_split d hVi n hQ T X Y)]
  exact intervalIntegral.integral_sub
    (upper_jost_density_intervalIntegrable hVi d.continuous (by positivity) hQ T X Y hT) hr

theorem horizon_left_direct_upper_arc (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (T X Y : ℝ) (hTd : T < |X-Y|) (hTs : T < -(X+Y)) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (horizonLeftDirectDensity d n T X Y) volume 0 π) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, ‖horizonLeftDirectDensity d n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, horizonLeftDirectDensity d n T X Y θ) atTop (𝓝 0) := by
  have hr := horizon_left_reflected_absolute_arc_vanishes d W hW hdw hVi T X Y hTs
  have he : ∀ᶠ n : ℕ in atTop, potentialMass d.V < (n:ℝ)/2+1/8 :=
    horizon_left_circle_radius_atTop.eventually_gt_atTop _
  have hfull := (upper_jost_absolute_arc_vanishes hVi d.continuous T X Y hTd).comp horizon_left_circle_radius_atTop
  have htotal := hfull.add hr.2
  simp only [add_zero] at htotal
  have hdi : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (horizonLeftDirectDensity d n T X Y) volume 0 π := by
    filter_upwards [he,hr.1] with n hn hrn
    have hu := upper_jost_density_intervalIntegrable hVi d.continuous (by positivity) hn T X Y hTd.le
    apply (hu.sub hrn).congr
    exact (horizon_left_direct_density_ae_split d hVi n hn T X Y).symm
  have habs : Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, ‖horizonLeftDirectDensity d n T X Y θ‖) atTop (𝓝 0) := by
    apply _root_.squeeze_zero' (Eventually.of_forall (fun n =>
      intervalIntegral.integral_nonneg pi_pos.le (fun θ _ => norm_nonneg _))) _ htotal
    filter_upwards [he,hr.1,hdi] with n hn hrn hd
    have hu := upper_jost_density_intervalIntegrable hVi d.continuous (by positivity) hn T X Y hTd.le
    calc
      _ ≤ ∫ θ in (0:ℝ)..π, (‖upperJostDensity hVi d.continuous ((n:ℝ)/2+1/8) T X Y θ‖+
          ‖horizonLeftReflectedDensity d n T X Y θ‖) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le hd.norm (hu.norm.add hrn.norm)
        intro θ hθ
        rw [horizon_left_direct_density_split d hVi n hn T X Y θ hθ]
        exact norm_sub_le _ _
      _ = _ := intervalIntegral.integral_add hu.norm hrn.norm
  refine ⟨hdi,habs,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact _root_.squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
    (Eventually.of_forall (fun n => intervalIntegral.norm_integral_le_integral_norm pi_pos.le)) habs

/-- At a separated causal front, the actual reflected arc still vanishes;
the actual direct arc has the nonzero pi/2 front inherited from the full
kernel. This is a physical strictness check, not a free-model inference. -/
theorem horizon_left_direct_front_limit (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (X Y : ℝ) (hfront : |X-Y| < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, horizonLeftDirectDensity d n |X-Y| X Y θ)
      atTop (𝓝 (π/2:ℂ)) := by
  have hfull := (upper_jost_front_arc_limit hVi d.continuous X Y).comp horizon_left_circle_radius_atTop
  have hr := horizon_left_reflected_arc_vanishes d W hW hdw hVi |X-Y| X Y hfront
  have hri := (horizon_left_reflected_absolute_arc_vanishes d W hW hdw hVi |X-Y| X Y hfront).1
  have ht := hfull.sub hr
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hri,horizon_left_circle_radius_atTop.eventually_gt_atTop (potentialMass d.V)] with n hn hQ
  exact (horizon_left_direct_integral_split d hVi n hQ |X-Y| X Y le_rfl hn).symm

theorem horizon_rw_left_direct_front (L : ℝ) (hL : 6 ≤ L) (X Y : ℝ) (hfront : |X-Y| < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftDirectDensity (physicalRWExpansion L) n |X-Y| X Y θ) atTop (𝓝 (π/2:ℂ)) :=
  horizon_left_direct_front_limit (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) X Y hfront

theorem horizon_zerilli_left_direct_front (lam : ℝ) (hlam : 2 ≤ lam) (X Y : ℝ)
    (hfront : |X-Y| < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftDirectDensity (physicalZerilliExpansion lam hlam) n |X-Y| X Y θ) atTop (𝓝 (π/2:ℂ)) :=
  horizon_left_direct_front_limit (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl (physical_zerilli_integrable hlam) X Y hfront

theorem horizon_rw_left_direct_absolute_upper_arc (L : ℝ) (hL : 6 ≤ L)
    (T X Y : ℝ) (hTd : T < |X-Y|) (hTs : T < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftDirectDensity (physicalRWExpansion L) n T X Y θ‖) atTop (𝓝 0) :=
  (horizon_left_direct_upper_arc (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) T X Y hTd hTs).2.1

theorem horizon_zerilli_left_direct_absolute_upper_arc (lam : ℝ) (hlam : 2 ≤ lam)
    (T X Y : ℝ) (hTd : T < |X-Y|) (hTs : T < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftDirectDensity (physicalZerilliExpansion lam hlam) n T X Y θ‖) atTop (𝓝 0) :=
  (horizon_left_direct_upper_arc (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl (physical_zerilli_integrable hlam) T X Y hTd hTs).2.1

end RWZ
