import RWZ.SpecialFrequencySelectionLimits
import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def selectionEulerSum (w : ℕ → ℂ) (N k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (m:ℂ)^k*selectionCoeff w N m*z^m

noncomputable def selectionLocalState (w : ℕ → ℂ) (N : ℕ) (X : ℂ) : RadialState :=
  (Complex.exp ((-(N:ℂ)/2)*X)*selectionEulerSum w N 0 (-Complex.exp X),
   Complex.exp ((-(N:ℂ)/2)*X)*
     ((-(N:ℂ)/2)*selectionEulerSum w N 0 (-Complex.exp X)+
       selectionEulerSum w N 1 (-Complex.exp X)))

/-- The finite coefficient limits commute with the full local Taylor series,
including its Euler derivative. The majorant is proved, not postulated. -/
theorem selection_euler_sum_limit (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hzR : R*‖z‖ < 1) :
    Tendsto (fun s => physicalFrobeniusEulerSum w s k z) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (selectionEulerSum w N k z)) := by
  obtain ⟨P,hP,hb⟩ := selection_uniform_bound w N hw0 hN hz hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have ht := tendsto_tsum_of_dominated_convergence hg
    (fun m => ((selection_all_coefficient_limit w N hw0 hN hz m).const_mul ((m:ℂ)^k)).mul_const (z^m))
    (hb.mono (fun s hs m => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring))
  exact ht

theorem selection_euler_summable (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hzR : R*‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(m:ℂ)^k*selectionCoeff w N m*z^m‖) := by
  obtain ⟨P,hP,hb⟩ := selection_uniform_bound w N hw0 hN hz hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro m
  have hm : ‖selectionCoeff w N m‖ ≤ P*R^m :=
    le_of_tendsto (selection_all_coefficient_limit w N hw0 hN hz m).norm (hb.mono (fun _ hs => hs m))
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem selection_local_state_limit (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (X : ℂ) (hX : R*‖-Complex.exp X‖ < 1) :
    Tendsto (fun s => (physicalFrobeniusHorizon w s X, physicalFrobeniusHorizonState w s X))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (selectionLocalState w N X)) := by
  have h0 := selection_euler_sum_limit w N hw0 hN hz hC hR hw 0 hX
  have h1 := selection_euler_sum_limit w N hw0 hN hz hC hR hw 1 hX
  have he : Tendsto (fun s : ℂ => Complex.exp (s*X)) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (Complex.exp ((-(N:ℂ)/2)*X))) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*X))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (he.mul h0).prodMk_nhds (he.mul (((tendsto_id.mono_left nhdsWithin_le_nhds).mul h0).add h1))

/-- Existing actual entire propagation transports the justified selected
Taylor state, giving a full finite horizon-state limit at every finite X. -/
theorem selection_continued_state_limit {V : ℝ → ℝ} (hV : Continuous V)
    (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0) (hN : 0 < N)
    (hz : physicalFrobeniusResidue w N = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (a : ℝ) (ha : R*Real.exp a < 1) (X : ℝ) :
    Tendsto (fun s => continuedHorizonState V w a s X) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalRadialPropagator V (-(N:ℂ)/2) a X (selectionLocalState w N a))) := by
  have hx : R*‖-Complex.exp (a:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using ha
  have hv := selection_local_state_limit w N hw0 hN hz hC hR hw a hx
  have hp := ((physical_radial_propagator_entire hV a X).continuous.tendsto (-(N:ℂ)/2)).mono_left
    (nhdsWithin_le_nhds (s := {-(N:ℂ)/2}ᶜ))
  have hc : Continuous (fun p : (RadialState →L[ℂ] RadialState) × RadialState => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hp.prodMk_nhds hv)

end RWZ
