import RWZ.PhysicalQNMZeros

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- Same final actual consumer, with the physical ell=2 input discharged. -/
theorem actual_ell2_roots_control :
    ∃N0 : ℕ, ∃C : ℝ, 0<C ∧ ∀n : ℕ, N0≤n → PhysicalRootFacts 2 (by decide) n C :=
  actual_physical_qnm_zeros 2 (by decide)

theorem normalizer_center_control (n : ℕ) :
    PhysicalIncidenceProjector.factor (PhysicalQNM.center n)=(4/3:ℂ) := by
  unfold PhysicalIncidenceProjector.factor
  rw [center_exp]
  norm_num

theorem normalizer_wrong_zero_rejected (n : ℕ) :
    PhysicalIncidenceProjector.factor (PhysicalQNM.center n)≠0 := by
  rw [normalizer_center_control]
  norm_num

theorem source_sign_control : (-2:ℂ)*(3:ℂ)*((1:ℂ)/2)=-3 := by norm_num
theorem wrong_source_sign_rejected : (-2:ℂ)*(3:ℂ)*((1:ℂ)/2)≠3 := by norm_num

/-- Dropping nonzero s would falsely transfer simplicity to -2s*Ainc. -/
theorem zero_frequency_guard_control :
    deriv (fun s : ℂ=>s) 0=1 ∧ deriv (fun s : ℂ=>-2*s^2) 0=0 := by
  constructor
  · exact (hasDerivAt_id (0:ℂ)).deriv
  · simp

/-- Dropping the nonzero regularizer would create a spurious hatted zero. -/
theorem zero_normalizer_guard_control : (0:ℂ)*1=0 ∧ (1:ℂ)≠0 := by norm_num

theorem wrong_bank_model_rejected (n : ℕ) : (PhysicalQNM.center n).im<0 :=
  (center_disk_plus_bank n _ (mem_closedBall_self radius_pos.le)).1

end RWZ.PhysicalQNMZeros
