import RWZ.RightDirectNIAMixedJump
import RWZ.PIAActualConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace RWZ.RightJost
open Set Filter Complex MeasureTheory
open scoped Topology

theorem nia_direct_density_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    ContinuousOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Ioi 0) := by
  apply (pia_density_continuous p ell hell hX hY (-T)).congr
  intro ν hν
  exact nia_direct_density_time_reversal p ell hell hν hX hY T

/-- Unlike the FULL lower cut, the DIRECT lower cut has decay with
T+X+Y. This is a uniform actual bound above nu=1, not a fitted estimate. -/
theorem nia_direct_density_high_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    ∃C : ℝ,0<C ∧ ∀ν : ℝ,1≤ν → ∀T : ℝ,
      ‖niaDirectCutDensity p ell ν X Y T‖≤C*Real.exp (-(T+(X+Y))*ν)/ν := by
  obtain ⟨C,hC,hb⟩ := pia_density_high_bound p ell hell hX hY
  refine ⟨C,hC,?_⟩
  intro ν hν T
  rw [nia_direct_density_time_reversal p ell hell (zero_lt_one.trans_le hν) hX hY T]
  simpa only [show -T-(X+Y)= -(T+(X+Y)) by ring] using hb ν hν (-T)

/-- Absolute ultraviolet convergence at EVERY positive lower cutoff.
This permits the direct component throughout the strict Region II.
It does NOT remove or fill the zero-frequency end. -/
theorem nia_direct_any_positive_cutoff_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : -(X+Y)<T) (ha : 0<a) :
    IntegrableOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Ioi a) := by
  have hT' : -T<X+Y := by linarith
  have hi := pia_high_integrable p ell hell hX hY hT'
  have hi' : IntegrableOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Ioi 1) := by
    apply hi.congr_fun
    intro ν hν
    exact (nia_direct_density_time_reversal p ell hell (zero_lt_one.trans hν) hX hY T).symm
    exact measurableSet_Ioi
  have hm : IntegrableOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Icc a 1) :=
    ((nia_direct_density_continuous p ell hell hX hY T).mono
      (show Icc a (1:ℝ)⊆Ioi 0 from fun ν hν=>ha.trans_le hν.1)).integrableOn_compact isCompact_Icc
  apply (hm.union hi').mono_set
  intro ν hν
  by_cases hν1 : ν≤1
  · exact Or.inl ⟨hν.le,hν1⟩
  · exact Or.inr (not_le.mp hν1)

theorem nia_direct_any_positive_cutoff_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : -(X+Y)<T) (ha : 0<a) :
    Tendsto (fun R : ℝ=>∫ν in a..R,niaDirectCutDensity p ell ν X Y T)
      atTop (𝓝 (∫ν in Ioi a,niaDirectCutDensity p ell ν X Y T)) :=
  intervalIntegral_tendsto_integral_Ioi a
    (nia_direct_any_positive_cutoff_integrable p ell hell hX hY hT ha) tendsto_id

/-- Strict early-time failure is also inherited from the SAME actual
physical strength. Equality in time is deliberately outside this packet. -/
theorem nia_direct_earlier_not_improper (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T< -(X+Y)) (ha : 0<a) :
    ¬∃l : ℂ,Tendsto (fun R : ℝ=>∫ν in a..R,niaDirectCutDensity p ell ν X Y T)
      atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  apply pia_actual_exterior_divergence p ell hell hX hY (by linarith : X+Y< -T) ha
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with R hR
  apply intervalIntegral.integral_congr
  intro ν hν
  rw [uIcc_of_le hR] at hν
  exact nia_direct_density_time_reversal p ell hell (ha.trans_le hν.1) hX hY T

/-- The ordinary divergence rules out ultraviolet L1 as well. -/
theorem nia_direct_earlier_not_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T< -(X+Y)) (ha : 0<a) :
    ¬IntegrableOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Ioi a) := by
  intro hi
  apply nia_direct_earlier_not_improper p ell hell hX hY hT ha
  exact ⟨_,intervalIntegral_tendsto_integral_Ioi a hi tendsto_id⟩

end RWZ.RightJost
