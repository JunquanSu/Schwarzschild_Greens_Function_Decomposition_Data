import RWZ.ExteriorCollarFrequencyOverlap
import RWZ.ExteriorCollarDescentBounds
import RWZ.HorizonFloquetPropagation

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def verticalState (p : Parity) (ell : ℕ) (h B sig : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  (ExteriorJost.spatialJost p ell sig s (descentPoint h B sig t),
   deriv (ExteriorJost.spatialJost p ell sig s) (descentPoint h B sig t)/(-s))

theorem descent_point_derivative (h B sig t : ℝ) :
    HasDerivAt (descentPoint h B sig) (-ExteriorJost.speed sig) t := by
  have hc : HasDerivAt (fun y : ℝ => ExteriorJost.speed sig*(y:ℂ)) (ExteriorJost.speed sig) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (ExteriorJost.speed sig)
  simpa only [descentPoint] using hc.const_sub (base h B sig)

theorem vertical_state_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1)
    {s : ℂ} (hs : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s sig).re) (t : ℝ) :
    HasDerivAt (fun u => (verticalState p ell h B sig s u).1)
      (descentK s sig*(verticalState p ell h B sig s t).2) t ∧
    HasDerivAt (fun u => (verticalState p ell h B sig s u).2)
      (descentK s sig*(verticalState p ell h B sig s t).1+
       descentWeight p ell h B sig s t*(verticalState p ell h B sig s t).1) t := by
  have hpoint : 0 < (descentPoint h B sig t).re := by rwa [descent_point_re]
  have hf := (ExteriorJost.spatial_jost_holomorphic p ell hell hsig hs hd _ hpoint).differentiableAt.hasDerivAt
  have hq := hf.scomp t (descent_point_derivative h B sig t)
  have hp := ((ExteriorJost.spatial_jost_ode p ell hell hpoint hsig hs hd).scomp
    t (descent_point_derivative h B sig t)).div_const (-s)
  constructor
  · convert hq using 1
    simp only [verticalState,descentK,smul_eq_mul]
    field_simp [hs]
    ring
  · convert hp using 1
    simp only [verticalState,descentK,descentWeight,descentPotential,smul_eq_mul]
    field_simp [hs]
    ring

/-- Same-bank finite descent. It starts from the two independently
identified far rows and uses actual initial-state uniqueness. -/
theorem descent_physical_bank (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig T : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : farHeight < B) (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (hsU : s ∈ overlapDomain eta sig) (hT : 0 ≤ T) :
    descentState p ell h B eta sig s T = verticalState p ell h B sig s T := by
  have hs : s ≠ 0 := by
    intro he
    have hd := hsU.1
    simp [he,damping,dampingDomain] at hd
  have hd0 : 0 ≤ (ExteriorJost.damping s sig).re := by rw [←damping_zero]; exact hsU.2.le
  have hr := far_bank_overlap p ell hell hh hh1 hB heta hsig
  have hinit : farState p ell h B eta sig s = verticalState p ell h B sig s 0 := by
    apply Prod.ext
    · change farJost p ell h B eta sig s 0 = _
      rw [show farJost p ell h B eta sig s 0 = ExteriorJost.outgoingJost p ell h sig s B from hr.1 hsU]
      simp only [verticalState,descentPoint,Complex.ofReal_zero,mul_zero,sub_zero]
      rw [base_eq_vertical_point,ExteriorJost.spatial_jost_ray]
    · change farPrime p ell h B eta sig s 0/(-s) = _
      rw [show farPrime p ell h B eta sig s 0 = ExteriorJost.outgoingPrime p ell h sig s B from hr.2 hsU]
      simp only [verticalState,descentPoint,Complex.ofReal_zero,mul_zero,sub_zero]
      rw [base_eq_vertical_point]
      rw [(ExteriorJost.spatial_jost_derivative_ray p ell hell hh hsig hs hd0 B).deriv]
  have he := horizon_floquet_propagation_unique (descentK s sig)
    (descent_weight_continuous p ell hell hh B sig s)
    (fun t => (vertical_state_rows p ell hell hh B hsig hs hd0 t).1)
    (fun t => (vertical_state_rows p ell hell hh B hsig hs hd0 t).2) T hT
  simpa only [descentState,hinit,Prod.mk.eta] using he

theorem descent_endpoint (h B sig : ℝ) : descentPoint h B sig B = (h:ℂ) := by
  unfold descentPoint base ExteriorJost.speed
  push_cast
  ring

theorem descent_physical_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : farHeight < B) (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (hsU : s ∈ overlapDomain eta sig) :
    descentState p ell h B eta sig s B =
      (ExteriorJost.spatialJost p ell sig s (h:ℂ),deriv (ExteriorJost.spatialJost p ell sig s) (h:ℂ)/(-s)) := by
  rw [descent_physical_bank p ell hell hh hh1 hB heta hsig hsU (by linarith [far_height_large]),
    verticalState,descent_endpoint]

end RWZ.ExteriorCollar
