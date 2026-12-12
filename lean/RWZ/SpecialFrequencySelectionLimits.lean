import RWZ.SpecialFrequencySelectionCoefficient
import RWZ.PhysicalFrobeniusUniform

namespace RWZ
open Finset Filter PowerSeries
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def selectionCoeff (w : ℕ → ℂ) (N m : ℕ) : ℂ :=
  selectionCoefficientGerm w N m (-(N:ℂ)/2)

theorem selection_all_residue_zero (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) (m : ℕ) :
    Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*physicalFrobeniusCoeff w s m)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
  have h := physical_frobenius_all_residue_limits w N hw0 hN m
  simpa [physical_reflected_residue_coeff, hz, neg_div, sub_neg_eq_add] using h

theorem selection_all_coefficient_analytic (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) (m : ℕ) :
    AnalyticAt ℂ (selectionCoefficientGerm w N m) (-(N:ℂ)/2) :=
  removable_germ_analytic (physical_frobenius_meromorphic w m _)
    (selection_all_residue_zero w N hw0 hN hz m)

theorem selection_all_coefficient_limit (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) (m : ℕ) :
    Tendsto (fun s => physicalFrobeniusCoeff w s m) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (selectionCoeff w N m)) :=
  removable_germ_limit (physical_frobenius_meromorphic w m _)
    (selection_all_residue_zero w N hw0 hN hz m)

theorem selection_prefix_value (w : ℕ → ℂ) (N m : ℕ) (hmN : m < N)
    (hw0 : w 0 = 0) (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) :
    selectionCoeff w N m = physicalFrobeniusCoeff w (-(N:ℂ)/2) m :=
  tendsto_nhds_unique (selection_all_coefficient_limit w N hw0 hN hz m)
    ((physical_frobenius_prefix_analytic w N m hmN).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem selection_coeff_unit (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) :
    selectionCoeff w N 0 = 1 := by
  rw [selection_prefix_value w N 0 hN hw0 hN hz, physical_frobenius_unit]

theorem selection_coeff_step (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0) (m : ℕ)
    (hm : 0 < m) (hmN : m ≠ N) :
    selectionCoeff w N m =
      (w m+∑ j ∈ Ico 1 m, w (m-j)*selectionCoeff w N j) /
        ((m:ℂ)*((m:ℂ)-(N:ℂ))) := by
  have hd : (m:ℂ)*((m:ℂ)-(N:ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hm.ne') (sub_ne_zero.mpr (by exact_mod_cast hmN))
  have hsum := tendsto_finset_sum (Ico 1 m) (fun j _ =>
    (selection_all_coefficient_limit w N hw0 hN hz j).const_mul (w (m-j)))
  have hden : Tendsto (fun s : ℂ => (m:ℂ)*((m:ℂ)+2*s))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 ((m:ℂ)*((m:ℂ)-(N:ℂ)))) := by
    have hc : ContinuousAt (fun s : ℂ => (m:ℂ)*((m:ℂ)+2*s)) (-(N:ℂ)/2) := by fun_prop
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> ring
  have ht := (hsum.const_add (w m)).div hden hd
  have heq : (fun s : ℂ => (w m+∑ j ∈ Ico 1 m, w (m-j)*physicalFrobeniusCoeff w s j) /
      ((m:ℂ)*((m:ℂ)+2*s))) = fun s => physicalFrobeniusCoeff w s m := by
    funext s
    exact (selection_coefficient_quotient w s m hm).symm
  change Tendsto (fun s : ℂ => (w m+∑ j ∈ Ico 1 m, w (m-j)*physicalFrobeniusCoeff w s j) /
    ((m:ℂ)*((m:ℂ)+2*s))) _ _ at ht
  rw [heq] at ht
  exact tendsto_nhds_unique (selection_all_coefficient_limit w N hw0 hN hz m) ht

theorem selection_coefficient_range_recurrence (w : ℕ → ℂ) (s : ℂ)
    (m : ℕ) (hm : 0 < m) :
    physicalFrobeniusCoeff w s m =
      (∑ j ∈ range m, w (m-j)*physicalFrobeniusCoeff w s j) /
        ((m:ℂ)*((m:ℂ)+2*s)) := by
  rw [selection_coefficient_quotient w s m hm]
  congr 1
  rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
  simp [physicalFrobeniusNumerator, physical_frobenius_unit]

/-- All unregularized coefficients share a geometric bound near a zero
obstruction. It is proved from their finite limits and the existing tail
instrument, not assumed to justify a subsequent interchange. -/
theorem selection_uniform_bound (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (hz : physicalFrobeniusResidue w N = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝[≠] (-(N:ℂ)/2), ∀ m,
      ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  let t : ℂ := -(N:ℂ)/2
  let S : ℝ := ‖t‖+1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*S+C+1)
  let P := 1+∑ j ∈ range M, (‖selectionCoeff w N j‖+1)/R^j
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun j _ => div_nonneg (by positivity) (pow_pos hR j).le)
  have hfinite : ∀ᶠ s in 𝓝[≠] t, ∀ j ∈ range M,
      ‖physicalFrobeniusCoeff w s j‖ ≤ P*R^j := by
    rw [eventually_all_finset]
    intro j hj
    have ht := (selection_all_coefficient_limit w N hw0 hN hz j).norm
    have hb := ht.eventually (eventually_lt_nhds (lt_add_one ‖selectionCoeff w N j‖))
    filter_upwards [hb] with s hs
    have hp := single_le_sum (fun j (_ : j ∈ range M) =>
      div_nonneg (show 0 ≤ ‖selectionCoeff w N j‖+1 by positivity) (pow_pos hR j).le) hj
    have he : ‖selectionCoeff w N j‖+1 ≤ P*R^j := by
      apply (div_le_iff₀ (pow_pos hR j)).mp
      dsimp [P]
      linarith
    exact hs.le.trans he
  have hS : ∀ᶠ s in 𝓝[≠] t, ‖s‖ ≤ S := by
    have ht : Tendsto (fun s : ℂ => ‖s‖) (𝓝[≠] t) (𝓝 ‖t‖) :=
      continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.eventually (eventually_lt_nhds (lt_add_one ‖t‖))).mono (fun _ h => h.le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  filter_upwards [hfinite,hS] with s hprefix hs
  apply physical_frobenius_uniform_tail w _ s M hC hR (le_trans zero_le_one hP) hs hM hw
  · intro j hj
    exact hprefix j (mem_range.mpr hj)
  · exact selection_coefficient_range_recurrence w s

end RWZ
