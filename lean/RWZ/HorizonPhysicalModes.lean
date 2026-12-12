import RWZ.HorizonPhysicalModesConvergence

namespace RWZ
open Real Filter Finset
open scoped Topology

/-- The globally propagated physical Frobenius family; the historical wrapper
name is retained, but its definition is now canonical at every finite X. -/
noncomputable def horizonModeFrobenius (p : Parity) (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  horizonModeCanonical p ell s X

/-- Actual canonical radial-family residue at every positive integer and every
finite real X, without a potential-mass cutoff. No Green quotient is asserted. -/
theorem horizon_physical_mode_radial_residue (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*horizonModeFrobenius p ell s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (horizonModeCoefficient p ell N*horizonModeRadial p ell N X)) := by
  cases p with
  | axial =>
    exact physical_rw_global_horizon_residue (multipoleL ell) N hN X
  | polar =>
    have hlam := horizon_mode_lambda_bound ell hell
    simpa only [horizonModeFrobenius,horizonModeCanonical,horizonModeRadial,
      horizonModeCoefficient,dif_pos hlam] using
      physical_zerilli_global_horizon_residue ((multipoleL ell-2)/2) hlam N hN X

theorem horizon_physical_upper_strict (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < -(X+Y)) :
    Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y 1 T‖) := by
  apply horizon_physical_modes_strict p ell hell
  linarith

theorem horizon_physical_lower_strict (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : X+Y < T) :
    Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y (-1) T‖) := by
  apply horizon_physical_modes_strict p ell hell
  linarith

/-- Upper equality T=-(X+Y): harmonic plus a proved absolutely summable error. -/
theorem horizon_physical_upper_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    Summable (fun n => horizonPhysicalMode p ell (n+1) X Y 1 (-(X+Y))-
      horizonModeHarmonic p n) ∧
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y 1 (-(X+Y))) atTop (𝓝 l)) ∧
    ¬ Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y 1 (-(X+Y))‖) := by
  have hg : X+Y+1*(-(X+Y)) = 0 := by ring
  exact ⟨horizon_physical_endpoint_remainder_summable p ell hell X Y 1 _ hg,
    horizon_physical_endpoint_ordered p ell hell X Y 1 _ hg,
    horizon_physical_endpoint_not_absolute p ell hell X Y 1 _ hg⟩

/-- Lower equality T=X+Y, with the same source-coordinate parity phase. -/
theorem horizon_physical_lower_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    Summable (fun n => horizonPhysicalMode p ell (n+1) X Y (-1) (X+Y)-
      horizonModeHarmonic p n) ∧
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y (-1) (X+Y)) atTop (𝓝 l)) ∧
    ¬ Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y (-1) (X+Y)‖) := by
  have hg : X+Y+(-1)*(X+Y) = 0 := by ring
  exact ⟨horizon_physical_endpoint_remainder_summable p ell hell X Y (-1) _ hg,
    horizon_physical_endpoint_ordered p ell hell X Y (-1) _ hg,
    horizon_physical_endpoint_not_absolute p ell hell X Y (-1) _ hg⟩

theorem horizon_physical_upper_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : -(X+Y) < T) :
    (¬ Tendsto (fun n => horizonPhysicalMode p ell (n+1) X Y 1 T) atTop (𝓝 0)) ∧
    ¬ ∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y 1 T) atTop (𝓝 l) := by
  have hg : 0 < X+Y+1*T := by linarith
  exact ⟨horizon_physical_modes_fail_term_test p ell hell X Y 1 T hg,
    horizon_physical_modes_exterior_diverge p ell hell X Y 1 T hg⟩

theorem horizon_physical_lower_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < X+Y) :
    (¬ Tendsto (fun n => horizonPhysicalMode p ell (n+1) X Y (-1) T) atTop (𝓝 0)) ∧
    ¬ ∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y (-1) T) atTop (𝓝 l) := by
  have hg : 0 < X+Y+(-1)*T := by linarith
  exact ⟨horizon_physical_modes_fail_term_test p ell hell X Y (-1) T hg,
    horizon_physical_modes_exterior_diverge p ell hell X Y (-1) T hg⟩

end RWZ
