import RWZ.NonASStripIncidence
import RWZ.HorizonCutCancellationAS

namespace RWZ.NonASStripIncidence
open Complex

/-- The first lattice integer, far below any asymptotic cutoff, is included
on both parities. -/
theorem actual_first_integer_control (p : Parity) :
    HorizonCutCancellation.reducedW p 2 (by decide) 1 1≠0 :=
  actual_reducedW_nonzero p 2 (by decide) (Or.inl rfl) (by decide)
    (by norm_num [removableASIndex])

theorem actual_first_integer_green_control (p : Parity) (X Y : ℝ) :
    AnalyticAt ℂ (fun s=>HorizonCutCancellation.clearedKernel p 2 (by decide) 1 1 s X Y)
      (HorizonCutCancellation.latticePoint 1) :=
  (actual_nonAS_green_extension p 2 (by decide) (Or.inl rfl) (by decide)
    (by norm_num [removableASIndex]) X Y).1

/-- Removing the AS guard is actually false for the physical polar source,
not merely a syntactic failure to apply a guarded theorem. -/
theorem actual_AS_guard_necessary :
    HorizonCutCancellation.reducedW .polar 2 (by decide) 1 (removableASIndex 2)=0 :=
  HorizonCutCancellation.actual_polar_AS_reduced_W_zero 2 (by decide) (Or.inl rfl)

theorem all_integer_nonzero_without_AS_guard_rejected :
    ¬∀N : ℕ,0<N→HorizonCutCancellation.reducedW .polar 2 (by decide) 1 N≠0 := by
  intro h
  exact h _ (removable_as_index_positive 2 (by decide)) actual_AS_guard_necessary

theorem actual_boundary_inverse_control (upper : Bool) :
    boundaryRho (1/4) upper 0=(1/4:ℂ) := by
  simpa using actual_boundary_rho_zero (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1) upper

theorem wrong_boundary_inverse_rejected (upper : Bool) : boundaryRho (1/4) upper 0≠(3/4:ℂ) := by
  rw [actual_boundary_inverse_control]
  norm_num

theorem actual_first_floquet_sign : horizonFloquetMultiplier (nu 1)= -1 := by
  simpa only [nu,pow_one] using HorizonRadialCompanion.actual_lattice_multiplier 1

theorem wrong_first_floquet_sign_rejected : horizonFloquetMultiplier (nu 1)≠1 := by
  rw [actual_first_floquet_sign]
  norm_num

/-- A singular-column planted state cannot pass the collinearity test.
This controls the determinant sign and the need for both ordinary rows. -/
theorem planted_noncollinear_rows : RWZ.wronskian 1 0 0 1=1 := by norm_num [RWZ.wronskian]

theorem planted_false_collinearity_rejected : RWZ.wronskian 1 0 0 1≠0 := by
  rw [planted_noncollinear_rows]
  norm_num

end RWZ.NonASStripIncidence
