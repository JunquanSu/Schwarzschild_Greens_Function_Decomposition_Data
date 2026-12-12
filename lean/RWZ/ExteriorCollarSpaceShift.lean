import RWZ.ExteriorCollarSpaceSeries

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

theorem spatial_potential_forward (p : Parity) (ell : ℕ) (X : ℂ) (eta sig : ℝ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ 0) :
    spatialPotential p ell (forwardPoint X eta sig t) eta sig u =
      spatialPotential p ell X eta sig (u-t) := by
  have hut : u-t ≤ 0 := by linarith
  unfold spatialPotential forwardPoint
  rw [abs_of_nonpos hu,abs_of_nonpos hut]
  push_cast
  congr 2
  ring

theorem spatial_envelope_forward (p : Parity) (ell : ℕ) (X z : ℂ) (eta sig : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ExteriorJost.envelope (spatialPotential p ell (forwardPoint X eta sig t) eta sig) z 0 =
      ExteriorJost.envelope (spatialPotential p ell X eta sig) z (-t) := by
  rw [envelope_local (fun u hu => spatial_potential_forward p ell X eta sig ht hu) z (le_refl 0),
    ExteriorJost.envelope_shift,zero_sub]

/-- This equality is causal spatial translation along ONE actual ray;
it is neither frequency reversal nor periodicity of the radial inverse. -/
theorem spatial_jost_forward (p : Parity) (ell : ℕ) (X s : ℂ) (eta sig : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    spatialJost p ell eta sig s (forwardPoint X eta sig t) =
      Complex.exp (-s*X)*ExteriorJost.wave (spatialPotential p ell X eta sig) (damping s eta sig) (-t) := by
  rw [spatialJost,spatial_envelope_forward p ell X _ eta sig ht]
  unfold ExteriorJost.wave
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  unfold forwardPoint damping
  push_cast
  ring

theorem spatial_potential_at_base (p : Parity) (ell : ℕ) (h B eta sig : ℝ) :
    spatialPotential p ell (base h B sig) eta sig = mirrorPotential p ell h B eta sig := rfl

theorem far_spatial_value (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) :
    spatialJost p ell eta sig s (base h B sig) = farJost p ell h B eta sig s 0 := by
  simp only [spatialJost,farJost,ExteriorJost.wave,neg_zero,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul,spatial_potential_at_base]

end RWZ.ExteriorCollar
