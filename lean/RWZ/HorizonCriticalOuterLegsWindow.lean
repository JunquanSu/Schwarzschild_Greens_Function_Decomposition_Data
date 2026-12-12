import RWZ.HorizonCriticalOuterLegsMass
import RWZ.HorizonMonodromyPhysical

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonCriticalOuterLegWeight (p : Parity) (ell : ℕ)
    (h α : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  horizonMonodromyPerturbation p ell h s (α+t)

noncomputable def horizonCriticalOuterLegFlow (p : Parity) (ell : ℕ)
    (h α : ℝ) (s : ℂ) (t : ℝ) : RadialState →L[ℂ] RadialState :=
  propagationSeries (horizonMonodromyGenerator (Complex.I*s)
    (horizonCriticalOuterLegWeight p ell h α s)) t

theorem horizon_critical_outer_leg_weight_continuous
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {h : ℝ} (hh : 0 < h)
    (α : ℝ) (s : ℂ) : Continuous (horizonCriticalOuterLegWeight p ell h α s) := by
  exact (horizon_monodromy_perturbation_continuous p ell hell h hh s).comp
    (continuous_const.add continuous_id)

theorem horizon_critical_outer_leg_shifted_mass
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h δ α : ℝ) (s : ℂ),
      0 < h → h ≤ 1 → 0 < δ → δ ≤ Real.pi →
      (α=0 ∨ α=Real.pi+δ) → ∀ T : ℝ, 0 ≤ T → T ≤ Real.pi-δ →
      (∫ t in (0:ℝ)..T, ‖horizonCriticalOuterLegWeight p ell h α s t‖) ≤ K/(‖s‖*δ) := by
  obtain ⟨K,hK,hb⟩ := horizon_critical_outer_legs_actual_mass p ell hell
  refine ⟨K,hK,?_⟩
  intro h δ α s hh hh1 hδ hδπ hα T hT hTδ
  have hlen : (0:ℝ) ≤ Real.pi-δ := by linarith
  have hc := (horizon_critical_outer_leg_weight_continuous p ell hell hh α s).norm
  have hpart : (∫ t in (0:ℝ)..T, ‖horizonCriticalOuterLegWeight p ell h α s t‖) ≤
      ∫ t in (0:ℝ)..Real.pi-δ, ‖horizonCriticalOuterLegWeight p ell h α s t‖ := by
    exact intervalIntegral.integral_mono_interval le_rfl hT hTδ
      (Eventually.of_forall (fun _ => norm_nonneg _)) (hc.intervalIntegrable _ _)
  apply hpart.trans
  simp only [horizonCriticalOuterLegWeight,horizonMonodromyPerturbation,norm_div,
    norm_mul,Complex.norm_I,one_mul]
  rw [intervalIntegral.integral_div]
  have hmass : (∫ t in (0:ℝ)..Real.pi-δ, ‖horizonPeriodPotential p ell h (α+t)‖) ≤ K/δ := by
    rcases hα with rfl | rfl
    · simpa only [zero_add] using (hb h δ hh hh1 hδ hδπ).1
    · rw [intervalIntegral.integral_comp_add_left
        (fun t => ‖horizonPeriodPotential p ell h t‖) (Real.pi+δ)]
      have he : Real.pi+δ+(Real.pi-δ)=2*Real.pi := by ring
      simpa only [add_zero,he] using (hb h δ hh hh1 hδ hδπ).2
  exact (div_le_div_of_nonneg_right hmass (norm_nonneg s)).trans_eq (by ring)

theorem horizon_critical_outer_leg_actual_ode
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {h : ℝ} (hh : 0 < h)
    (α : ℝ) (s : ℂ) (v : RadialState) (t : ℝ) :
    HasDerivAt (fun u => horizonCriticalOuterLegFlow p ell h α s u v)
      (Complex.I*s*(horizonCriticalOuterLegFlow p ell h α s t v).2,
       Complex.I*s*(horizonCriticalOuterLegFlow p ell h α s t v).1+
         horizonCriticalOuterLegWeight p ell h α s t*
           (horizonCriticalOuterLegFlow p ell h α s t v).1) t := by
  simpa only [horizonCriticalOuterLegFlow,horizon_monodromy_generator_apply] using
    propagation_action_derivative
      (horizon_monodromy_generator_continuous (Complex.I*s)
        (horizon_critical_outer_leg_weight_continuous p ell hell hh α s)) v t

theorem horizon_critical_outer_leg_initial
    (p : Parity) (ell : ℕ) (h α : ℝ) (s : ℂ) :
    horizonCriticalOuterLegFlow p ell h α s 0 = ContinuousLinearMap.id ℂ RadialState :=
  propagation_series_initial _

end RWZ
