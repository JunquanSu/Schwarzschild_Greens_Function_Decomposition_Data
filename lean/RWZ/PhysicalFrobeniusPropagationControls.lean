import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Set Filter
open scoped Topology

/-- An independent exact free-ODE control of interval orientation and both
state components. It does not evaluate the ordered series against itself. -/
theorem physical_free_zero_propagator (a X : ℝ) (u v : ℂ) :
    physicalRadialPropagator (fun _ => 0) 0 a X (u,v) = (u+((X:ℂ)-(a:ℂ))*v,v) := by
  let f := fun Y : ℝ => u+((Y:ℂ)-(a:ℂ))*v
  have hf (Y : ℝ) : HasDerivAt f v Y := by
    have h := (((hasDerivAt_id Y).ofReal_comp.sub_const (a:ℂ)).mul_const v).const_add u
    simpa only [Complex.ofReal_one,one_mul] using h
  have hder : deriv f = fun _ => v := funext (fun Y => (hf Y).deriv)
  have hff (Y : ℝ) : HasDerivAt (deriv f) ((0^2+((0:ℝ):ℂ))*f Y) Y := by
    rw [hder]
    simpa using (hasDerivAt_const Y v)
  have h := physical_radial_propagator_reproduces continuous_const (0:ℂ) a
    (fun Y => (hf Y).differentiableAt.hasDerivAt) hff X
  simpa [f,hder] using h

theorem propagation_free_orientation_control :
    physicalRadialPropagator (fun _ => 0) 0 0 1 (0,1) = ((1:ℂ),1) := by
  simpa using physical_free_zero_propagator 0 1 0 1

theorem propagation_wrong_orientation_rejected :
    physicalRadialPropagator (fun _ => 0) 0 0 1 (0,1) ≠ ((-1:ℂ),1) := by
  rw [propagation_free_orientation_control]
  intro he
  have hh := congrArg Prod.fst he
  norm_num at hh

theorem zero_potential_obstruction_control (N : ℕ) : physicalSourceResidue (fun _ => 0) N = 0 := by
  simp [physicalSourceResidue,physicalFrobeniusResidue,horizonObstruction]

/-- Includes miraculous/zero-obstruction indices without asserting either a
nonzero pole or equality of a field-assigned resonant point value with a germ. -/
theorem canonical_horizon_zero_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N)
    (hzero : physicalSourceResidue d.w N = 0) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*canonicalHorizon d s X)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
  simpa only [hzero,zero_mul] using canonical_horizon_residue d N hN X

end RWZ
