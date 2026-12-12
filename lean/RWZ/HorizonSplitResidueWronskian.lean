import RWZ.PhysicalFrobeniusPropagation

/-! Paper convention: W[u,v]=u v'-v u', k=i*s, hence 2ik=-2s.
All physical horizon functions are the actual constructed canonical family. -/
namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

def HorizonNonresonant (s : ℂ) : Prop := ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0

noncomputable def horizonBasisWronskian (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) : ℂ :=
  canonicalHorizon d s X*deriv (canonicalHorizon d (-s)) X-
    deriv (canonicalHorizon d s) X*canonicalHorizon d (-s) X

theorem horizon_nonresonant_unit_state (d : PhysicalHorizonExpansion) (s : ℂ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) :
    Tendsto (fun X => canonicalHorizon d s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (canonicalHorizon d s) X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1) :=
  continued_horizon_unit_state d.continuous d.w _ (horizonExpansionEnd d)
    (by dsimp [horizonExpansionAnchor]; linarith) s hs0 d.zero hs d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d) (horizon_expansion_source d)

theorem horizon_basis_wronskian_derivative (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) :
    HasDerivAt (horizonBasisWronskian d s) 0 X := by
  have hs : HasDerivAt (canonicalHorizon d s) (deriv (canonicalHorizon d s) X) X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).differentiableAt.hasDerivAt
  have hm : HasDerivAt (canonicalHorizon d (-s)) (deriv (canonicalHorizon d (-s)) X) X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) (-s) X).differentiableAt.hasDerivAt
  have hd := (hs.mul (canonical_horizon_ode d (-s) X)).sub ((canonical_horizon_ode d s X).mul hm)
  convert hd using 1
  simp only [neg_sq]
  ring

theorem horizon_basis_wronskian_constant (d : PhysicalHorizonExpansion) (s : ℂ) (X Y : ℝ) :
    horizonBasisWronskian d s X = horizonBasisWronskian d s Y :=
  is_const_of_deriv_eq_zero (fun Z => (horizon_basis_wronskian_derivative d s Z).differentiableAt)
    (fun Z => (horizon_basis_wronskian_derivative d s Z).deriv) X Y

private theorem normalized_wronskian (s E F u up v vp : ℂ) (hs : s ≠ 0)
    (hE : E ≠ 0) (hF : F ≠ 0) (hEF : E*F = 1) :
    u*vp-up*v = (-s)*(u/E)*(vp/((-s)*F))-s*(up/(s*E))*(v/F) := by
  have heq : F = E⁻¹ := by
    apply mul_left_cancel₀ hE
    rw [hEF,mul_inv_cancel₀ hE]
  subst F
  field_simp [hs,hE]
  <;> ring

theorem horizon_basis_wronskian_limit (d : PhysicalHorizonExpansion) (s : ℂ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) :
    Tendsto (horizonBasisWronskian d s) atBot (𝓝 (-2*s)) := by
  have hS := horizon_nonresonant_unit_state d s hs0 hs
  have hM := horizon_nonresonant_unit_state d (-s) (neg_ne_zero.mpr hs0) hms
  have ht := ((hS.1.mul hM.2).const_mul (-s)).sub ((hS.2.mul hM.1).const_mul s)
  simp only [one_mul,mul_one] at ht
  convert ht using 1
  · funext X
    have he : Complex.exp (s*(X:ℂ))*Complex.exp ((-s)*(X:ℂ)) = 1 := by
      rw [←Complex.exp_add,show s*(X:ℂ)+(-s)*(X:ℂ)=0 by ring,Complex.exp_zero]
    exact (normalized_wronskian s _ _ _ _ _ _ hs0 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) he).trans (by ring)
  · congr 1
    ring

/-- Exact actual horizon basis normalization, including the sign that fixes
both split residues. Neither a Green identity nor a WKB premise is assumed. -/
theorem horizon_basis_wronskian (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) :
    horizonBasisWronskian d s X = -2*s := by
  have hc : Tendsto (horizonBasisWronskian d s) atBot (𝓝 (horizonBasisWronskian d s X)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (horizon_basis_wronskian_constant d s Y X).symm))
  exact tendsto_nhds_unique hc (horizon_basis_wronskian_limit d s hs0 hs hms)

end RWZ
