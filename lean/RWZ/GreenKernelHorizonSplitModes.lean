import RWZ.GreenKernelHorizonSplitResidue
import RWZ.HorizonSplitResidueUpperModes

/-! Actual ALL-N PIA reflected residue series, N=n+1 from n=0.
The residues are defined by punctured limits of the existing coefficient
split, not by setting them equal to a desired canonical sequence.
-/
namespace RWZ.GreenKernel.HorizonSplit
open Set Filter MeasureTheory Finset
open scoped Topology

noncomputable def piaFrequency (n : ℕ) : ℂ := Complex.I*(((n+1:ℕ):ℂ)/2)

noncomputable def piaResidue (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) : ℂ :=
  limUnder (𝓝[≠] (piaFrequency n))
    (fun k : ℂ => (k-piaFrequency n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)

theorem pia_residue_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-piaFrequency n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)
      (𝓝[≠] (piaFrequency n))
      (𝓝 (-Complex.I*horizonDirectResidue (horizonUpperModesExpansion p ell hell) (n+1) X Y)) :=
  (physical_all_N_residues p ell hell (n+1) (by omega) X Y).2

theorem pia_residue_eq_neg_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    piaResidue p ell hell n X Y = -horizonModeResidueProduct p ell (n+1) X Y := by
  have hh := (pia_residue_limit p ell hell n X Y).limUnder_eq
  change piaResidue p ell hell n X Y = _ at hh
  rw [neg_mul,horizon_upper_modes_direct_product] at hh
  exact hh

theorem pia_residue_spec (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-piaFrequency n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)
      (𝓝[≠] (piaFrequency n)) (𝓝 (piaResidue p ell hell n X Y)) := by
  have hh := pia_residue_limit p ell hell n X Y
  rw [neg_mul,horizon_upper_modes_direct_product] at hh
  simpa only [pia_residue_eq_neg_product] using hh

/-- Upper counterclockwise factor +i and the actual reflected k-residue. -/
noncomputable def piaTerm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) : ℂ :=
  Complex.I*Complex.exp (-Complex.I*piaFrequency n*(T:ℂ))*piaResidue p ell hell n X Y

theorem pia_exponential (n : ℕ) (T : ℝ) :
    Complex.exp (-Complex.I*piaFrequency n*(T:ℂ)) =
      (Real.exp (((n+1:ℕ):ℝ)*T/2):ℂ) := by
  have hi : -Complex.I*piaFrequency n = ((n+1:ℕ):ℂ)/2 := by
    unfold piaFrequency
    rw [←mul_assoc,show -Complex.I*Complex.I=(1:ℂ) by simp,one_mul]
  rw [hi,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- +i orientation times the -i reflected k-residue gives the existing
canonical upper summand, with exp(+N*T/2). No suffix is discarded. -/
theorem pia_term_eq_canonical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) :
    piaTerm p ell hell n X Y T = horizonPhysicalMode p ell (n+1) X Y 1 T := by
  unfold piaTerm
  rw [pia_exponential,pia_residue_eq_neg_product]
  unfold horizonPhysicalMode
  simp only [mul_one]
  ring

theorem pia_strict_absolute (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < -(X+Y)) :
    Summable (fun n => ‖piaTerm p ell hell n X Y T‖) := by
  simpa only [pia_term_eq_canonical] using horizon_physical_upper_strict p ell hell X Y T hT

theorem pia_strict_ordered (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < -(X+Y)) :
    Tendsto (fun n => ∑ j ∈ range n, piaTerm p ell hell j X Y T)
      atTop (𝓝 (∑' j, piaTerm p ell hell j X Y T)) :=
  (summable_norm_iff.mp (pia_strict_absolute p ell hell X Y T hT)).hasSum.tendsto_sum_nat

theorem pia_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    Summable (fun n => piaTerm p ell hell n X Y (-(X+Y))-horizonModeHarmonic p n) ∧
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, piaTerm p ell hell j X Y (-(X+Y)))
      atTop (𝓝 l)) ∧
    ¬Summable (fun n => ‖piaTerm p ell hell n X Y (-(X+Y))‖) := by
  simpa only [pia_term_eq_canonical] using horizon_physical_upper_endpoint p ell hell X Y

theorem pia_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : -(X+Y) < T) :
    (¬Tendsto (fun n => piaTerm p ell hell n X Y T) atTop (𝓝 0)) ∧
    ¬∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, piaTerm p ell hell j X Y T) atTop (𝓝 l) := by
  simpa only [pia_term_eq_canonical] using horizon_physical_upper_exterior p ell hell X Y T hT

/-- The old proved high-N suffix is preserved exactly as a restriction of
the new actual all-N time series. Its historical API is left untouched. -/
theorem old_suffix_eq_restriction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) :
    horizonUpperModesTerm p ell hell n X Y T =
      piaTerm p ell hell (n+(horizonUpperModesStart (physicalPotential p ell)-1)) X Y T := by
  rw [horizon_upper_modes_term_eq_shifted,pia_term_eq_canonical]

end RWZ.GreenKernel.HorizonSplit

#print axioms RWZ.GreenKernel.HorizonSplit.pia_residue_spec
#print axioms RWZ.GreenKernel.HorizonSplit.pia_term_eq_canonical
#print axioms RWZ.GreenKernel.HorizonSplit.pia_endpoint
