import RWZ.HorizonCutCancellationState

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

/-- A true actual outgoing value is nonzero somewhere on EVERY right
tail. Otherwise its first row and ordinary derivative vanish on an open
interval,contradicting the proved physical right-basis W=-2s. -/
theorem actual_UP_nonzero_right (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (a : ℝ) :
    ∃ Y : ℝ,a≤Y ∧ ContinuedUP.value p ell σ (latticePoint N) Y≠0 := by
  classical
  by_contra hnot
  have hz (Y : ℝ) (hY : a≤Y) : ContinuedUP.value p ell σ (latticePoint N) Y=0 := by
    by_contra hne
    exact hnot ⟨Y,hY,hne⟩
  let b : ℝ := a+1
  have hv := hz b (by dsimp [b];linarith)
  have heq : ContinuedUP.value p ell σ (latticePoint N) =ᶠ[𝓝 b] (fun _ => (0:ℂ)) := by
    filter_upwards [eventually_gt_nhds (show a<b by dsimp [b];linarith)] with Y hY
    exact hz Y hY.le
  have hd : ContinuedUP.first p ell σ (latticePoint N) b=0 := by
    have hh := heq.deriv_eq
    rw [(ContinuedUP.value_hasDerivAt p ell hell σ (latticePoint N) b).deriv] at hh
    simpa using hh
  have hs : latticePoint N≠0 := div_ne_zero
    (neg_ne_zero.mpr (by exact_mod_cast hN.ne')) (by norm_num)
  have hdam : 0≤(ExteriorJost.damping (latticePoint N) σ).re := by
    rw [latticePoint,HorizonObstructionParity.lattice_damping_zero]
  have hw := ContinuedUP.global_basis_W p ell hell hσ hs hdam b
  simp only [wronskian,hv,hd,mul_zero,zero_mul,sub_self] at hw
  exact (mul_ne_zero (by norm_num : (-2:ℂ)≠0) hs) hw.symm

end RWZ.HorizonCutCancellation
