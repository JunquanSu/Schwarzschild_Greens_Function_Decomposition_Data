import RWZ.ExteriorInverseGeometry
import Mathlib.Topology.MetricSpace.Contracting

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

abbrev ExteriorFarBall (X : ℂ) := closedBall X (‖X‖/4)

private instance (X : ℂ) : Nonempty (ExteriorFarBall X) :=
  ⟨⟨X,mem_closedBall_self (by positivity)⟩⟩
private instance (X : ℂ) : CompleteSpace (ExteriorFarBall X) := isClosed_closedBall.completeSpace_coe

noncomputable def exteriorFarMap (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    ExteriorFarBall X → ExteriorFarBall X := fun ρ =>
  ⟨exteriorFarPhi X ρ,by
    apply mem_closedBall.mpr
    exact (exterior_far_phi_bound hX ρ.property).trans (by have hh := norm_nonneg X; linarith)⟩

theorem exterior_far_map_contracting (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    ContractingWith (1/2) (exteriorFarMap X hX) := by
  refine ⟨by change (1/2:ℝ) < 1; norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (exteriorFarPhi X u) (exteriorFarPhi X v) ≤ (1/2:ℝ)*dist (u:ℂ) (v:ℂ)
  simp only [dist_eq_norm]
  exact exterior_far_phi_lipschitz hX u.property v.property

noncomputable def exteriorFarRho (X : ℂ) : ℂ := by
  classical
  exact if hX : X ∈ exteriorFarDomain then
    (ContractingWith.fixedPoint (exteriorFarMap X hX) (exterior_far_map_contracting X hX) : ExteriorFarBall X)
  else 0

/-- Actual defining equation, actual distance estimate and actual radial
Log sheet, obtained from a convergent Banach contraction. -/
theorem exterior_far_inverse (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    exteriorFarRho X+Complex.log (exteriorFarRho X-1) = X ∧
      ‖exteriorFarRho X-X‖ ≤ ‖X‖/8 ∧
      exteriorFarRho X-1 ∈ Complex.slitPlane ∧
      3*‖X‖/4 ≤ ‖exteriorFarRho X‖ := by
  let ρ : ExteriorFarBall X := ContractingWith.fixedPoint (exteriorFarMap X hX)
    (exterior_far_map_contracting X hX)
  have hf := ContractingWith.fixedPoint_isFixedPt (exterior_far_map_contracting X hX)
  have he : exteriorFarPhi X ρ = (ρ:ℂ) := congrArg (fun t : ExteriorFarBall X => (t:ℂ)) hf
  have hb := exterior_far_phi_bound hX ρ.property
  rw [he] at hb
  rw [exteriorFarRho,dif_pos hX]
  change (ρ:ℂ)+Complex.log ((ρ:ℂ)-1) = X ∧ ‖(ρ:ℂ)-X‖ ≤ ‖X‖/8 ∧
    (ρ:ℂ)-1 ∈ Complex.slitPlane ∧ 3*‖X‖/4 ≤ ‖(ρ:ℂ)‖
  refine ⟨?_,hb,exterior_far_radial_slit hX ρ.property,(exterior_far_radial_bounds hX ρ.property).2.2⟩
  dsimp [exteriorFarPhi] at he
  linear_combination -he

theorem exterior_far_unique (X ρ : ℂ) (hX : X ∈ exteriorFarDomain)
    (hρ : ρ ∈ closedBall X (‖X‖/4)) (he : ρ+Complex.log (ρ-1) = X) :
    ρ = exteriorFarRho X := by
  let t : ExteriorFarBall X := ⟨ρ,hρ⟩
  have hf : Function.IsFixedPt (exteriorFarMap X hX) t := by
    apply Subtype.ext
    change exteriorFarPhi X ρ = ρ
    dsimp [exteriorFarPhi]
    linear_combination -he
  have hh := (exterior_far_map_contracting X hX).fixedPoint_unique hf
  have hc := congrArg (fun t : ExteriorFarBall X => (t:ℂ)) hh
  simpa only [exteriorFarRho,dif_pos hX] using hc

theorem exterior_far_real_positive {x : ℝ} (hx : (x:ℂ) ∈ exteriorFarDomain) : 8 < x := by
  have hn : ‖(x:ℂ)‖ = |x| := by simp
  rcases hx.2.2 with h|h
  · simp only [ofReal_re,hn] at h
    have hp : 0 < x := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ |x|/2) h
    simpa [abs_of_pos hp] using hx.1
  · simp only [ofReal_im,abs_zero] at h
    linarith [norm_nonneg (x:ℂ)]

/-- The constructed complex far inverse is the ACTUAL real exterior
inverse on their real overlap, rather than an unlabelled root. -/
theorem exterior_far_real (x : ℝ) (hx : (x:ℂ) ∈ exteriorFarDomain) :
    exteriorFarRho (x:ℂ) = (exteriorRho x:ℂ) := by
  have hxp := exterior_far_real_positive hx
  have hp := exterior_rho_gt_one x
  have hi := exterior_inverse x
  have htwo : 2 ≤ exteriorRho x := by
    by_contra h
    have hh := tortoise_strictMono hp (by norm_num : (2:ℝ) ∈ Ioi 1) (lt_of_not_ge h)
    rw [exterior_inverse] at hh
    norm_num [tortoise] at hh
    linarith
  have hl : 0 ≤ Real.log (exteriorRho x-1) := Real.log_nonneg (by linarith)
  have hi' : exteriorRho x+Real.log (exteriorRho x-1) = x := hi
  have hrx : exteriorRho x ≤ x := by linarith
  have hlog : Real.log (exteriorRho x-1) ≤ x/8 := by
    have hh := hx.2.1
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)] at hh
    have hmono := Real.log_le_log (by linarith : 0 < exteriorRho x-1)
      (show exteriorRho x-1 ≤ 2*x by linarith)
    linarith [Real.pi_pos]
  have hmem : (exteriorRho x:ℂ) ∈ closedBall (x:ℂ) (‖(x:ℂ)‖/4) := by
    rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith : exteriorRho x-x ≤ 0)]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)]
    linarith
  have hc : (exteriorRho x:ℂ)+Complex.log ((exteriorRho x:ℂ)-1) = (x:ℂ) := by
    rw [show (exteriorRho x:ℂ)-1 = ((exteriorRho x-1:ℝ):ℂ) by push_cast; rfl,
      ←Complex.ofReal_log (by linarith : 0 ≤ exteriorRho x-1),←Complex.ofReal_add]
    exact congrArg Complex.ofReal hi'
  exact (exterior_far_unique (x:ℂ) (exteriorRho x:ℂ) hx hmem hc).symm

theorem exterior_far_injective {X Y : ℂ} (hX : X ∈ exteriorFarDomain)
    (hY : Y ∈ exteriorFarDomain) (he : exteriorFarRho X = exteriorFarRho Y) : X = Y := by
  rw [←(exterior_far_inverse X hX).1,he,(exterior_far_inverse Y hY).1]

end RWZ
