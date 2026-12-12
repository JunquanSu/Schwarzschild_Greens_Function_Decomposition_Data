import RWZ.ActualBankDarbouxUP

/-! Complete actual ordinary continued Green quotient, source +1. -/
namespace RWZ.ActualBankDarboux
open Set Filter Complex ExteriorJost GreenKernel
open scoped Topology
set_option maxHeartbeats 1800000

/-- The ACTUAL horizon unit normalization, including its derivative row,
for either parity on each strict bank. No desired matching premise. -/
theorem incoming_unit_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    Tendsto (fun X => (ContinuedUP.incoming p ell hell s).value X/Complex.exp (s*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (ContinuedUP.incoming p ell hell s).value X/(s*Complex.exp (s*(X:ℂ))))
      atBot (𝓝 1) :=
  horizon_nonresonant_unit_state (horizonUpperModesExpansion p ell hell) s
    (guards hd 0).1 (full_kernel_bank_nonresonant hd)

/-- Actual normalized full W, not the opposite-UP basis W. -/
theorem fullW_parity (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    ContinuedUP.fullW .polar ell hell σ s = ContinuedUP.fullW .axial ell hell σ s :=
  physical_pair_wronskian_parity (multipole_L_bound ell hell) s
    (guards hd _).2.1 (guards hd _).2.2
    (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.classical .axial ell hell σ s)
    (ContinuedUP.incoming .polar ell hell s) (ContinuedUP.classical .polar ell hell σ s)
    (incoming_normalized ell hell hσ hd) (up_normalized ell hell hσ hd)

/-- C is automatically nonzero on either genuine strict bank. -/
theorem frequency_factor_nonzero (ell : ℕ) {σ : ℝ} {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) : (darbouxGamma (multipoleL ell):ℂ)^2-s^2 ≠ 0 := by
  rw [show (darbouxGamma (multipoleL ell):ℂ)^2-s^2 =
    ((darbouxGamma (multipoleL ell):ℂ)+s)*((darbouxGamma (multipoleL ell):ℂ)-s) by ring]
  exact mul_ne_zero (guards hd _).2.1 (guards hd _).2.2

/-- Full actual min/max Green transform. Its numerator is exactly D on
the IN endpoint times D on the UP endpoint, with PLUS at BOTH endpoints.
This formula is exact even at X=Y as an ordinary quotient; no distributional
derivative at the diagonal is asserted. All W and frequency factors remain. -/
theorem green_minmax (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s ≠ 0) (X Y : ℝ) :
    ContinuedUP.green .polar ell hell σ s X Y =
      (deriv (ContinuedUP.incoming .axial ell hell s).value (min X Y)+
        physicalDarbouxU (multipoleL ell) (min X Y)*
          (ContinuedUP.incoming .axial ell hell s).value (min X Y))*
      (ContinuedUP.first .axial ell σ s (max X Y)+
        physicalDarbouxU (multipoleL ell) (max X Y)*ContinuedUP.value .axial ell σ s (max X Y))/
      (((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*ContinuedUP.fullW .axial ell hell σ s) := by
  have h := physical_pair_kernel_parity (multipole_L_bound ell hell) s
    (guards hd _).2.1 (guards hd _).2.2
    (ContinuedUP.incoming .axial ell hell s) (ContinuedUP.classical .axial ell hell σ s)
    (ContinuedUP.incoming .polar ell hell s) (ContinuedUP.classical .polar ell hell σ s)
    hW (incoming_normalized ell hell hσ hd) (up_normalized ell hell hσ hd) X Y
  change ContinuedUP.green .polar ell hell σ s X Y =
    darbouxWave (physicalDarbouxU (multipoleL ell)) (ContinuedUP.incoming .axial ell hell s).value (min X Y)*
    darbouxWave (physicalDarbouxU (multipoleL ell)) (ContinuedUP.value .axial ell σ s) (max X Y)/
    (((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*ContinuedUP.fullW .axial ell hell σ s) at h
  simpa only [darbouxWave,ContinuedUP.value_derivative .axial ell hell σ s] using h

/-- The parity transformed actual resolvent has the correct radial +delta
source. Neither fullW nonvanishing nor the source factor is silently dropped. -/
theorem green_source (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s ≠ 0) (Y : ℝ) :
    derivWithin (fun X => ContinuedUP.green .polar ell hell σ s X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green .polar ell hell σ s X Y) (Iic Y) Y = 1 :=
  ContinuedUP.green_source_jump .polar ell hell σ s
    (by rwa [fullW_parity ell hell hσ hd]) Y

/-- Same sourceW normalization as physical incidence: W=-2s Ainc. -/
theorem fullW_incidence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    ContinuedUP.fullW p ell hell σ s = -2*s*PhysicalIncidence.Ainc p ell hell σ s := by
  rw [PhysicalIncidence.fullW_eq_incidence p ell hell σ (guards hd 0).1]
  ring

/-- s=-ik maps either lower frequency bank to the strict damping domain.
The additional k.im<0 is the physical lower half-plane; the identity works
on the whole strict bank, so equality-time front issues do not enter. -/
theorem lower_bank_domain {σ : ℝ} {k : ℂ} (hside : 0 < σ*k.re) :
    -I*k ∈ rayDampingDomain σ := by
  simpa [rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im,mul_comm] using hside

/-- Actual physical lower-bank Green transform, BOTH sigma signs. -/
theorem lower_bank_green (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {k : ℂ} (_hlower : k.im < 0)
    (hside : 0 < σ*k.re) (hW : ContinuedUP.fullW .axial ell hell σ (-I*k) ≠ 0)
    (X Y : ℝ) :
    ContinuedUP.green .polar ell hell σ (-I*k) X Y =
      (deriv (ContinuedUP.incoming .axial ell hell (-I*k)).value (min X Y)+
        physicalDarbouxU (multipoleL ell) (min X Y)*
          (ContinuedUP.incoming .axial ell hell (-I*k)).value (min X Y))*
      (ContinuedUP.first .axial ell σ (-I*k) (max X Y)+
        physicalDarbouxU (multipoleL ell) (max X Y)*ContinuedUP.value .axial ell σ (-I*k) (max X Y))/
      (((darbouxGamma (multipoleL ell):ℂ)^2-(-I*k)^2)*ContinuedUP.fullW .axial ell hell σ (-I*k)) :=
  green_minmax ell hell hσ (lower_bank_domain hside) hW X Y

end RWZ.ActualBankDarboux
