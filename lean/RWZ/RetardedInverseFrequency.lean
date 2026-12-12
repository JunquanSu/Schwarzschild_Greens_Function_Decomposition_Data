import RWZ.PhysicalGreenFront
import RWZ.GreenKernelVolterraHolomorphicGreen

namespace RWZ.RetardedInverse
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- SAME mass-free actual physical kernel, identified with the Born sum
only where that convergent series is used. Its actual columns and W are
proved physical inputs; the desired identification is not a premise. -/
theorem actual_upper_born_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {s : ℂ} (hs : 0<s.re) (hq : potentialMass (physicalPotential p ell)<2*‖s‖)
    (X Y : ℝ) : upperPhysicalKernel p ell hell s hs X Y=
      ∑' n, bornTerm (physicalPotential p ell) (Complex.I*s) Y n X := by
  have hin := Volt.inClassical_decay hs (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
  have hup := Volt.upClassical_decay hs (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
  exact radialKernel_eq_born hs (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1 hq _ _
    (Volt.physical_all_UHP_W_nonzero p ell hell hs) hin.1 hin.2 hup.1 hup.2 X Y

/-- Exact actual remainder estimate before a simpler quadratic envelope.
It applies to the actual continued physical kernel in the open UHP. -/
theorem actual_upper_remainder_sharp (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {s : ℂ} (hs : 0<s.re) (hq : potentialMass (physicalPotential p ell)<2*‖s‖)
    (X Y : ℝ) :
    ‖upperPhysicalKernel p ell hell s hs X Y-freeKernel (Complex.I*s) X Y‖≤
      Real.exp (-s.re*|X-Y|)*potentialMass (physicalPotential p ell)/
        (2*‖s‖*(2*‖s‖-potentialMass (physicalPotential p ell))) := by
  rw [actual_upper_born_identity p ell hell hs hq]
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.I_mul_im] using
    born_remainder_bound (k:=Complex.I*s) (by simpa using hs.le)
      (physical_potential_properties p ell hell).2.1
      (by simpa only [norm_mul,Complex.norm_I,one_mul] using hq) X Y

theorem actual_upper_remainder_quadratic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {s : ℂ} (hs : 0<s.re) (hq : potentialMass (physicalPotential p ell)≤‖s‖)
    (X Y : ℝ) :
    ‖upperPhysicalKernel p ell hell s hs X Y-freeKernel (Complex.I*s) X Y‖≤
      Real.exp (-s.re*|X-Y|)*potentialMass (physicalPotential p ell)/(2*‖s‖^2) := by
  have hn : 0<‖s‖ := hs.trans_le (Complex.re_le_norm s)
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg fun x=>abs_nonneg _
  have hsmall : potentialMass (physicalPotential p ell)<2*‖s‖ := by linarith
  apply (actual_upper_remainder_sharp p ell hell hs hsmall X Y).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h := mul_le_mul_of_nonneg_left hq (by positivity : 0≤2*‖s‖)
  nlinarith only [h]

end RWZ.RetardedInverse
