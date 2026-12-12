import RWZ.Born

namespace RWZ
open Real MeasureTheory Set Filter
open scoped Topology

/-- Joint measurability of the recursively constructed kernel terms. -/
theorem born_parameter_measurable {V : ℝ → ℝ} (hV : Measurable V)
    {k : ℝ → ℂ} (hk : Measurable k) (y : ℝ) :
    ∀ n : ℕ, Measurable (fun p : ℝ × ℝ => bornTerm V (k p.1) y n p.2) := by
  intro n
  induction n with
  | zero =>
      simp only [bornTerm,freeKernel]
      fun_prop
  | succ n ih =>
      have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
          freeKernel (k p.1.1) p.1.2 p.2*(V p.2:ℂ)*bornTerm V (k p.1.1) y n p.2) := by
        have hi : Measurable (fun p : (ℝ × ℝ) × ℝ => bornTerm V (k p.1.1) y n p.2) :=
          ih.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) (measurable_fst.fst.prodMk measurable_snd)
        have hK : Measurable (fun p : (ℝ × ℝ) × ℝ => freeKernel (k p.1.1) p.1.2 p.2) := by
          unfold freeKernel
          fun_prop
        exact (hK.mul (Complex.continuous_ofReal.measurable.comp (hV.comp measurable_snd))).mul hi
      exact hmeas.stronglyMeasurable.integral_prod_right.measurable

/-- A parameterized Born sum is measurable when its convergence conditions
hold throughout the parameter domain. -/
theorem born_sum_parameter_measurable {V : ℝ → ℝ} (hVm : Measurable V) (hV : Integrable V)
    {k : ℝ → ℂ} (hkm : Measurable k) (hk : ∀ θ, 0 ≤ (k θ).im)
    (hs : ∀ θ, potentialMass V < 2*‖k θ‖) (x y : ℝ) :
    Measurable (fun θ => ∑' n, bornTerm V (k θ) y n x) := by
  have hm (n : ℕ) : StronglyMeasurable (fun θ => bornTerm V (k θ) y n x) :=
    ((born_parameter_measurable hVm hkm y n).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  apply StronglyMeasurable.measurable
  apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ) (fun n => Finset.stronglyMeasurable_sum (Finset.range n) (fun i _ => hm i))
  apply tendsto_pi_nhds.mpr
  intro θ
  exact ((born_series_bound x y (hk θ) hV (hs θ)).1.hasSum.tendsto_sum_nat)
end RWZ
