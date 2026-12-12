import RWZ.BesselMatchVolterra
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Topology.Piecewise

/-! Actual ordered majorant primitive for regular Bessel perturbation.
The h input is the frozen actual Bessel kernel majorant, not an arbitrary
bounded kernel. Exact cumulative moments will supply every factorial. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselPerturbationMass (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..max s 0, besselMatchMajorant t

theorem bessel_perturbation_majorant_nonpositive {s : ℝ} (hs : s ≤ 0) :
    besselMatchMajorant s = 0 := by
  simp [besselMatchMajorant, show s ≤ 1 by linarith, Real.sqrt_eq_zero_of_nonpos hs]

theorem bessel_perturbation_majorant_integrable : Integrable besselMatchMajorant :=
  bessel_match_majorant_integrable.integrable_of_forall_not_mem_eq_zero
    (fun _ hs => bessel_perturbation_majorant_nonpositive (le_of_not_gt hs))

theorem bessel_perturbation_majorant_continuousOn :
    ContinuousOn besselMatchMajorant (Ioi (0 : ℝ)) := by
  have hsmall : ContinuousOn (fun t : ℝ => 1 / Real.sqrt t) (Ioi 0) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn (fun _ ht => (Real.sqrt_pos.2 ht).ne')
  have hlarge : ContinuousOn (fun t : ℝ => 1 / (t * Real.sqrt t)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      (fun _ ht => (mul_pos ht (Real.sqrt_pos.2 ht)).ne')
  unfold besselMatchMajorant
  apply ContinuousOn.if _ (hsmall.mono inter_subset_left) (hlarge.mono inter_subset_left)
  intro a ha
  have hmem : a ∈ frontier (Iic (1 : ℝ)) := ha.2
  have ha1 : a = 1 := by simpa only [frontier_Iic, mem_singleton_iff] using hmem
  rw [ha1]
  norm_num

theorem bessel_perturbation_mass_continuous : Continuous besselPerturbationMass :=
  (continuous_primitive (fun _ _ => bessel_perturbation_majorant_integrable.intervalIntegrable) 0).comp
    (continuous_id.max continuous_const)

theorem bessel_perturbation_mass_zero : besselPerturbationMass 0 = 0 := by
  simp [besselPerturbationMass]

theorem bessel_perturbation_mass_eq_integral {s : ℝ} (hs : 0 ≤ s) :
    besselPerturbationMass s = ∫ t : ℝ in Ioc 0 s, besselMatchMajorant t := by
  rw [besselPerturbationMass, max_eq_left hs, intervalIntegral.integral_of_le hs]

theorem bessel_perturbation_mass_bounds (s : ℝ) :
    0 ≤ besselPerturbationMass s ∧ besselPerturbationMass s ≤ 4 := by
  have he : besselPerturbationMass s = ∫ t : ℝ in Ioc 0 (max s 0), besselMatchMajorant t := by
    rw [besselPerturbationMass, intervalIntegral.integral_of_le (le_max_right s 0)]
  rw [he]
  refine ⟨?_, bessel_match_majorant_partial_integral⟩
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (bessel_match_majorant_pos ht.1).le

theorem bessel_perturbation_mass_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt besselPerturbationMass (besselMatchMajorant s) s := by
  have hc := bessel_perturbation_majorant_continuousOn
  have h : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, besselMatchMajorant t)
      (besselMatchMajorant s) s :=
    integral_hasDerivAt_right bessel_perturbation_majorant_integrable.intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hc.continuousAt (isOpen_Ioi.mem_nhds hs))
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
  have hx' : 0 < x := by simpa only [Set.mem_Ioi] using hx
  simp only [besselPerturbationMass, max_eq_left hx'.le]

theorem bessel_perturbation_mass_moment_integrable (n : ℕ) :
    IntegrableOn (fun t => besselMatchMajorant t * besselPerturbationMass t ^ n) (Ioi (0 : ℝ)) := by
  have hb (t : ℝ) : ‖besselPerturbationMass t ^ n‖ ≤ (4 : ℝ) ^ n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (bessel_perturbation_mass_bounds t).1 n)]
    exact pow_le_pow_left₀ (bessel_perturbation_mass_bounds t).1 (bessel_perturbation_mass_bounds t).2 n
  have h := bessel_perturbation_majorant_integrable.bdd_mul
    (bessel_perturbation_mass_continuous.pow n).aestronglyMeasurable ⟨4 ^ n, hb⟩
  simpa only [mul_comm] using h.integrableOn

/-- Exact ordered simplex moment, before any iterate or exponential bound. -/
theorem bessel_perturbation_mass_moment (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t : ℝ in Ioc 0 s, besselMatchMajorant t * besselPerturbationMass t ^ n) =
      besselPerturbationMass s ^ (n + 1) / (n + 1 : ℕ) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) :
      HasDerivAt (fun x => besselPerturbationMass x ^ (n + 1) / (n + 1 : ℕ))
        (besselMatchMajorant t * besselPerturbationMass t ^ n) t := by
    convert ((bessel_perturbation_mass_hasDerivAt ht.1).pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have hc : ContinuousOn (fun x => besselPerturbationMass x ^ (n + 1) / (n + 1 : ℕ)) (Icc 0 s) :=
    ((bessel_perturbation_mass_continuous.pow (n + 1)).div_const _).continuousOn
  have hi : IntervalIntegrable (fun t => besselMatchMajorant t * besselPerturbationMass t ^ n) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact (bessel_perturbation_mass_moment_integrable n).mono_set (fun _ ht => ht.1)
  have h := integral_eq_sub_of_hasDerivAt_of_le hs hc hd hi
  rw [intervalIntegral.integral_of_le hs, bessel_perturbation_mass_zero,
    zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] at h
  exact h

end RWZ
