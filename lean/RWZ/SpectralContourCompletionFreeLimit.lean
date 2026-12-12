import RWZ.SpectralContourCompletionFreeBounds

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem free_time_bottom_limit {τ : ℝ} (hτ : 0<τ) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,freeTimeScalar τ (point 1 x (-R))) atTop (𝓝 0) := by
  have hExp : Tendsto (fun R : ℝ => Real.exp (-(τ*R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hτ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hExp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact free_time_bottom_bound τ hR

theorem free_time_vertical_limit {τ c : ℝ} (hτ : 0<τ) (hc : 0<c)
    {η : ℝ} (hη : η=1 ∨ η= -1) :
    Tendsto (fun R : ℝ => ∫ y in -R..c,freeTimeScalar τ (point 1 (η*R) y)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun R : ℝ => (1/(2*R))*Real.exp (τ*c)/τ) atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero.const_mul (Real.exp (τ*c)/(2*τ))
    simpa only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_zero,zero_mul,mul_assoc,mul_comm,mul_left_comm] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hInv
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have he : |η*R|=R := by rcases hη with rfl|rfl <;> simp [abs_of_pos hR]
  exact free_time_vertical_bound hτ hR hc he

/-- Actual ordinary symmetric cutoff, not the assigned Bochner integral
of the non-L1 free kernel. Only the strict post-front domain is asserted. -/
theorem free_time_scalar_inverse_limit {τ c : ℝ} (hτ : 0<τ) (hc : 0<c) :
    (∀ R : ℝ,IntervalIntegrable (fun x => freeTimeScalar τ (point 1 x c)) volume (-R) R) ∧
    Tendsto (fun R : ℝ => (1/(2*Real.pi:ℂ))*
      ∫ x in -R..R,freeTimeScalar τ (point 1 x c)) atTop (𝓝 (-1/2:ℂ)) := by
  refine ⟨fun R => (free_time_horizontal_continuous τ hc.ne').intervalIntegrable (-R) R,?_⟩
  have hB := free_time_bottom_limit hτ
  have hR := free_time_vertical_limit (η:=1) hτ hc (Or.inl rfl)
  have hL := free_time_vertical_limit (η:= -1) hτ hc (Or.inr rfl)
  have hlim := (((hB.add (hR.const_mul I)).sub (hL.const_mul I)).sub_const (Real.pi:ℂ)).const_mul
    (1/(2*Real.pi:ℂ))
  have heq : ∀ᶠ R : ℝ in atTop,
      (1/(2*Real.pi:ℂ))*
        ((∫ x in -R..R,freeTimeScalar τ (point 1 x (-R)))+
          I*(∫ y in -R..c,freeTimeScalar τ (point 1 R y))-
          I*(∫ y in -R..c,freeTimeScalar τ (point 1 (-R) y))-(Real.pi:ℂ))=
      (1/(2*Real.pi:ℂ))*(∫ x in -R..R,freeTimeScalar τ (point 1 x c)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hRpos
    have hp := (free_time_rectangle_period τ (neg_neg_of_pos hRpos) hRpos (neg_neg_of_pos hRpos) hc).2
    unfold rectangleBoundary at hp
    congr 1
    linear_combination hp
  have hfinal : (1/(2*Real.pi:ℂ))*(-(Real.pi:ℂ))=(-1/2:ℂ) := by
    have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  have hlim' : Tendsto (fun R : ℝ => (1/(2*Real.pi:ℂ))*
      ((∫ x in -R..R,freeTimeScalar τ (point 1 x (-R)))+
        I*(∫ y in -R..c,freeTimeScalar τ (point 1 R y))-
        I*(∫ y in -R..c,freeTimeScalar τ (point 1 (-R) y))-(Real.pi:ℂ)))
      atTop (𝓝 (-1/2:ℂ)) := by
    simpa only [one_mul,neg_one_mul,mul_zero,zero_add,zero_sub,neg_zero,hfinal] using hlim
  exact hlim'.congr' heq

end RWZ.SpectralContourCompletion
