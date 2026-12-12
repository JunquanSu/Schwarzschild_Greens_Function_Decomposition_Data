import RWZ.RightDirectNIAMixedIntegral
import RWZ.NIAGlobalLimits

namespace RWZ.RightJost
open Set Filter Complex MeasureTheory
open scoped Topology

/-- A physical distinction, not a notational warning: in strict Region II
these two ACTUAL cut integrals have different ultraviolet behavior. -/
theorem actual_regionII_cut_distinction (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T a : ℝ} (hX : 0<X) (hY : 0<Y) (ha : 0<a)
    (hdir : |X-Y|<T) (hrefl : T<X+Y) :
    IntegrableOn (fun ν=>niaDirectCutDensity p ell ν X Y T) (Ioi a) ∧
      ¬∃l : ℂ,Tendsto (fun R : ℝ=>∫ν in (0:ℝ)..R,
        NIAHighFrequency.rawTimeDensity p ell hell ν X Y T) atTop (𝓝 l) := by
  have hT0 : 0<T := (abs_nonneg (X-Y)).trans_lt hdir
  refine ⟨nia_direct_any_positive_cutoff_integrable p ell hell hX hY (by linarith) ha,?_⟩
  apply NIAGlobal.actual_full_NIA_earlier_not_improper p ell hell hX.ne' hY.ne'
  simpa only [NIAHighFrequency.spatialBudget,abs_of_pos hX,abs_of_pos hY] using hrefl

theorem actual_regionII_known_case (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    IntegrableOn (fun ν=>niaDirectCutDensity p ell ν 3 2 2) (Ioi 1) ∧
      ¬∃l : ℂ,Tendsto (fun R : ℝ=>∫ν in (0:ℝ)..R,
        NIAHighFrequency.rawTimeDensity p ell hell ν 3 2 2) atTop (𝓝 l) := by
  exact actual_regionII_cut_distinction p ell hell (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem actual_earlier_known_case (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ¬IntegrableOn (fun ν=>niaDirectCutDensity p ell ν 3 2 (-6)) (Ioi 1) :=
  nia_direct_earlier_not_integrable p ell hell (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end RWZ.RightJost
