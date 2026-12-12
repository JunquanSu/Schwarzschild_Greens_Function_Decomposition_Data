import RWZ.RegularizedIncidenceParityOverlap
import RWZ.ContinuedUPFrequency
import RWZ.HorizonSplitResidueWronskian

/-! Actual ordinary IN Darboux on both genuine strict banks. -/
namespace RWZ.ActualBankDarboux
open Set Filter Complex ExteriorJost GreenKernel
open scoped Topology
set_option maxHeartbeats 1800000

/-- Bank geometry excludes zero and BOTH special factors, without an AS assumption. -/
theorem guards {σ : ℝ} {s : ℂ} (hd : s ∈ rayDampingDomain σ) (γ : ℝ) :
    s ≠ 0 ∧ (γ:ℂ)+s ≠ 0 ∧ (γ:ℂ)-s ≠ 0 := by
  refine ⟨?_,?_,exterior_parity_strict_factor hd γ⟩
  · intro h; simpa [h,rayDampingDomain,damping] using hd
  · intro h
    apply exterior_parity_strict_factor hd (-γ)
    push_cast
    linear_combination -h

/-- The genuine UHP canonical-IN equality; no continued parity input. -/
theorem incoming_UHP (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ} (hs : 0 < s.re) :
    (fun X => darbouxWave (physicalDarbouxU (multipoleL ell))
      (ContinuedUP.incoming .axial ell hell s).value X /
      ((darbouxGamma (multipoleL ell):ℂ)+s)) =
      (ContinuedUP.incoming .polar ell hell s).value := by
  exact physical_canonical_in_parity (multipole_L_bound ell hell) s hs

/-- First row from frequency analyticity of the ACTUAL canonical horizon. -/
theorem incoming_row (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) (X : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*(ContinuedUP.incoming .polar ell hell s).value X =
      deriv (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell s).value X := by
  apply exterior_parity_identity hσ
    (fun t ht => (analyticAt_const.add analyticAt_id).mul
      (PhysicalIncidence.H_rows_strict_analytic .polar ell hell X σ ht).1)
    (fun t ht => (PhysicalIncidence.H_rows_strict_analytic .axial ell hell X σ ht).2.add
      (analyticAt_const.mul (PhysicalIncidence.H_rows_strict_analytic .axial ell hell X σ ht).1))
    (fun t ht htr => ?_) hd
  have h := (div_eq_iff (guards ht (darbouxGamma (multipoleL ell))).2.1).mp
    (congrFun (incoming_UHP ell hell htr) X)
  dsimp only [Pi.add_apply,Pi.mul_apply,id_eq] at *
  dsimp [darbouxWave] at h
  linear_combination -h

/-- Second row by actual spatial differentiation and the actual RW ODE. -/
theorem incoming_rows (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) (X : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*(ContinuedUP.incoming .polar ell hell s).value X =
      deriv (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell s).value X ∧
    ((darbouxGamma (multipoleL ell):ℂ)+s)*deriv (ContinuedUP.incoming .polar ell hell s).value X =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*deriv (ContinuedUP.incoming .axial ell hell s).value X := by
  refine ⟨incoming_row ell hell hσ hd X,?_⟩
  have he : (fun x => ((darbouxGamma (multipoleL ell):ℂ)+s)*
      (ContinuedUP.incoming .polar ell hell s).value x) =
      darbouxWave (physicalDarbouxU (multipoleL ell))
        (ContinuedUP.incoming .axial ell hell s).value :=
    funext (incoming_row ell hell hσ hd)
  have hZ := ((ContinuedUP.incoming .polar ell hell s).hasDeriv_value X).const_mul
    ((darbouxGamma (multipoleL ell):ℂ)+s)
  rw [he] at hZ
  have h := hZ.unique (physical_darboux_classical_first (multipole_L_bound ell hell) s
    (ContinuedUP.incoming .axial ell hell s) X)
  convert h using 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Ordinary normalization, valid on BOTH banks and every real X. -/
theorem incoming_normalized (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    (fun X => darbouxWave (physicalDarbouxU (multipoleL ell))
      (ContinuedUP.incoming .axial ell hell s).value X/
      ((darbouxGamma (multipoleL ell):ℂ)+s)) =
      (ContinuedUP.incoming .polar ell hell s).value := by
  funext X
  apply (div_eq_iff (guards hd _).2.1).mpr
  exact (incoming_row ell hell hσ hd X).symm.trans (mul_comm _ _)

end RWZ.ActualBankDarboux
