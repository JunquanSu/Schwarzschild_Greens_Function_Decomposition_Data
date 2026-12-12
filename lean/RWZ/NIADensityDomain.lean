import RWZ.NIADensityReal
import RWZ.SpecialFrequencyRemovableEll

namespace RWZ
open Real Complex Set Filter GreenKernel
open scoped Topology ComplexConjugate

/-- Physical generic NIA domain. Horizon normalization poles and full Green
zeros are distinct exclusions; neither is erased by totalized division. -/
def NIARegular (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (ν : ℝ) : Prop :=
  0 < ν ∧ HorizonNonresonant (-(ν:ℂ)) ∧ ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0

theorem nia_density_horizon_lattice (ν : ℝ) :
    HorizonNonresonant (-(ν:ℂ)) ↔ ∀ m : ℕ, 0 < m → (m:ℝ) ≠ 2*ν := by
  constructor
  · intro hs m hm he
    apply hs m hm
    apply Complex.ext
    · simp [Complex.add_re,Complex.mul_re]
      linarith
    · simp
  · intro hs m hm he
    have hr := congrArg Complex.re he
    simp [Complex.add_re,Complex.mul_re] at hr
    exact hs m hm (by linarith)

theorem nia_density_AS_lattice_excluded (ell : ℕ) (hell : 2 ≤ ell) :
    ¬ HorizonNonresonant (-(darbouxGamma (multipoleL ell):ℂ)) := by
  rw [nia_density_horizon_lattice]
  intro hs
  exact hs (removableASIndex ell) (removable_as_index_positive ell hell)
    (removable_as_index_frequency ell)

theorem nia_density_regular_excludes_AS (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hreg : NIARegular p ell hell ν) : ν ≠ darbouxGamma (multipoleL ell) := by
  intro he
  apply nia_density_AS_lattice_excluded ell hell
  simpa only [he] using hreg.2.1

/-- Exact physical strength parity, valid even at AS because its only
cancelled real denominator gamma+nu is positive. This is NOT full-G parity. -/
theorem nia_density_strength_parity (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : 0 < ν) :
    niaStrengthReal .polar ell ν=
      (darbouxGamma (multipoleL ell)-ν)/(darbouxGamma (multipoleL ell)+ν)*niaStrengthReal .axial ell ν :=
  exterior_parity_nia_strength ell hell hν

theorem nia_density_Z_AS_strength_zero (ell : ℕ) (hell : 2 ≤ ell) :
    niaStrengthReal .polar ell (darbouxGamma (multipoleL ell))=0 :=
  exterior_parity_nia_AS_zero ell hell

/-- Bounded actual-function consumer. The explicit regular domain discharges
the two bank/source safeguards; no lower zero-free theorem is a premise. -/
theorem nia_density_regular_real_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hreg : NIARegular p ell hell ν) (X Y : ℝ) :
    niaGreenJump p ell hell ν X Y/(2*(Real.pi:ℂ)*Complex.I)=(niaRealDensity p ell hell ν X Y:ℂ) :=
  nia_density_real_formula p ell hell hreg.1 hreg.2.1 hreg.2.2 X Y

end RWZ
