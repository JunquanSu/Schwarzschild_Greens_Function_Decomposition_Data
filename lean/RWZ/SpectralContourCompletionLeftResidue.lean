import RWZ.SpectralContourCompletionLeftDirect
import RWZ.HorizonSplitResidueUpperModesBasic

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

noncomputable def leftPole (η : ℝ) (N : ℕ) : ℂ := I*((η:ℂ)*(N:ℂ)/2)

theorem left_pole_phase (η T : ℝ) (N : ℕ) :
    Complex.exp (-I*leftPole η N*(T:ℂ))=(Real.exp ((N:ℝ)*η*T/2):ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  unfold leftPole
  push_cast
  ring_nf
  simp
  ring

theorem left_weight_residue (f : ℂ→ℂ) (a r : ℂ) (T : ℝ)
    (h : Tendsto (fun k : ℂ=>(k-a)*f k) (𝓝[≠] a) (𝓝 r)) :
    Tendsto (fun k : ℂ=>(k-a)*(Complex.exp (-I*k*(T:ℂ))*f k)) (𝓝[≠] a)
      (𝓝 (Complex.exp (-I*a*(T:ℂ))*r)) := by
  have he : Tendsto (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))) (𝓝[≠] a)
      (𝓝 (Complex.exp (-I*a*(T:ℂ)))) :=
    (by fun_prop : ContinuousAt (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))) a).tendsto.mono_left nhdsWithin_le_nhds
  exact (he.mul h).congr' (Eventually.of_forall (fun k=>by ring))

theorem left_expansion_eq_modes (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    horizonArcExpansion p ell hell=horizonUpperModesExpansion p ell hell := by cases p <;> rfl

/-- EVERY positive integer, including all exceptional low indices, uses
the actual source residue. No large-mass/Neumann cutoff appears. -/
theorem actual_left_direct_lattice_residues (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (N : ℕ) (hN : 0<N) :
    Tendsto (fun k : ℂ=>(k-leftPole 1 N)*leftDirectIntegrand p ell hell T X Y k)
      (𝓝[≠] (leftPole 1 N))
      (𝓝 ((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)) ∧
    Tendsto (fun k : ℂ=>(k-leftPole (-1) N)*leftDirectIntegrand p ell hell T X Y k)
      (𝓝[≠] (leftPole (-1) N))
      (𝓝 ((Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)) := by
  let d := horizonArcExpansion p ell hell
  have hd : I*horizonDirectResidue d N X Y=horizonModeResidueProduct p ell N X Y := by
    rw [show d=horizonUpperModesExpansion p ell hell from left_expansion_eq_modes p ell hell]
    exact horizon_upper_modes_direct_product p ell hell N X Y
  have hp := left_weight_residue (fun k=>horizonDirectSplitK d k X Y) _ _ T
    (horizon_direct_pia_k_residue d N hN X Y)
  have hm := left_weight_residue (fun k=>horizonDirectSplitK d k X Y) _ _ T
    (horizon_direct_nia_k_residue d N hN X Y)
  have hap : leftPole 1 N=I*((N:ℂ)/2) := by unfold leftPole;push_cast;ring
  have ham : leftPole (-1) N=I*(-(N:ℂ)/2) := by unfold leftPole;push_cast;ring
  rw [←hap,hd,left_pole_phase] at hp
  rw [←ham,hd,left_pole_phase] at hm
  constructor
  · simpa only [leftDirectIntegrand,horizonDirectSplitK,d,mul_one] using hp
  · simpa only [leftDirectIntegrand,horizonDirectSplitK,d,mul_neg_one,neg_mul] using hm

theorem actual_left_lattice_mode_signs (p : Parity) (ell : ℕ) (_hell : 2≤ell)
    (T X Y : ℝ) (N : ℕ) :
    (-I)*((Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)=
      horizonPhysicalMode p ell N X Y (-1) T ∧
    I*(-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))=
      horizonPhysicalMode p ell N X Y 1 T := by
  unfold horizonPhysicalMode
  constructor
  · rw [show (N:ℝ)*(-1)*T/2= -(N:ℝ)*T/2 by ring]
    ring
  · simp only [mul_one]
    ring

end RWZ.SpectralContourCompletion
