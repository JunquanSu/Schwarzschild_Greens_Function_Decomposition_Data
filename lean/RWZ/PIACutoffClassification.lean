import RWZ.PIAActualConvergence

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Changing a strictly positive lower endpoint adds a finite integral.
This does not assert anything about the zero-frequency endpoint. -/
theorem ordinary_improper_change_lower {f : ℝ → ℂ} {a b : ℝ} {l : ℂ}
    (hc : ContinuousOn f (Ioi 0)) (ha : 0<a) (hb : 0<b)
    (hl : Tendsto (fun B : ℝ => ∫ ν in a..B,f ν) atTop (𝓝 l)) :
    Tendsto (fun B : ℝ => ∫ ν in b..B,f ν) atTop
      (𝓝 ((∫ ν in b..a,f ν)+l)) := by
  have hba : IntervalIntegrable f volume b a := by
    apply (hc.mono ?_).intervalIntegrable
    intro ν hν
    exact (lt_min hb ha).trans_le hν.1
  apply (tendsto_const_nhds.add hl).congr'
  filter_upwards [eventually_ge_atTop a] with B hB
  have hab : IntervalIntegrable f volume a B := by
    apply (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le hB]
    intro ν hν
    exact ha.trans_le hν.1
  exact intervalIntegral.integral_add_adjacent_intervals hba hab

end RWZ

namespace RWZ.RightJost
open Set Filter MeasureTheory intervalIntegral ExteriorCriticalReturn
open scoped Topology

/-- ACTUAL front classification for EVERY positive ultraviolet lower
cutoff. No cutoff is fitted or selected to remove finite-frequency behavior. -/
theorem pia_actual_front_any_positive_cutoff (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y a : ℝ} (hX : 0<X) (hY : 0<Y) (ha : 0<a) :
    (∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B,piaCutDensity p ell ν X Y (X+Y)) atTop (𝓝 l)) ∧
      ¬ IntegrableOn (fun ν => piaCutDensity p ell ν X Y (X+Y)) (Ioi a) := by
  obtain ⟨b,hb,⟨l,hl⟩,_⟩ := pia_actual_front_convergence p ell hell hX hY
  constructor
  · exact ⟨_,ordinary_improper_change_lower
      (pia_density_continuous p ell hell hX hY (X+Y)) hb ha hl⟩
  · intro habs
    obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
    have hq' (ν : ℝ) (hν : max ν0 a≤ν) :
        |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν :=
      hq ν ((le_max_left _ _).trans hν)
    apply pia_endpoint_not_absolute_given_strength p ell hell hX hY hCq.le hq'
    apply habs.mono_set
    intro ν hν
    exact lt_of_le_of_lt ((le_max_right ν0 a).trans (le_max_right 1 (max ν0 a))) hν

end RWZ.RightJost
