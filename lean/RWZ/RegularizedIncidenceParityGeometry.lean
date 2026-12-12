import RWZ.RegularizedIncidenceParityOverlap

namespace RWZ.RegularizedIncidenceParity
open Set Filter Metric Complex Real ExteriorJost
open scoped Topology

noncomputable def radius (ell : ℕ) : ℝ :=
  max (max (RegularizedIncidenceQuadrant.originRadius .axial ell)
    (RegularizedIncidenceQuadrant.originRadius .polar ell))
    (darbouxGamma (multipoleL ell)+1)+1

theorem origin_radius_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    RegularizedIncidenceQuadrant.originRadius p ell=8*multipoleL ell+5 := by
  unfold RegularizedIncidenceQuadrant.originRadius PhysicalIncidenceProjector.threshold
  rw [physical_potential_mass p ell hell]
  have h : 1 ≤ 8*multipoleL ell+5 := by have := multipole_L_bound ell hell; linarith
  convert max_eq_right h using 1
  ring

/-- Closed polynomial mode input for the automatic radius. This uses
the proved equality of the actual RW/Z absolute potential masses. -/
theorem radius_formula (ell : ℕ) (hell : 2 ≤ ell) :
    radius ell=max (8*multipoleL ell+5) (darbouxGamma (multipoleL ell)+1)+1 := by
  rw [radius,origin_radius_formula .axial ell hell,origin_radius_formula .polar ell hell,max_self]

theorem radius_origins (ell : ℕ) :
    RegularizedIncidenceQuadrant.originRadius .axial ell < radius ell ∧
    RegularizedIncidenceQuadrant.originRadius .polar ell < radius ell := by
  have h := le_max_left (max (RegularizedIncidenceQuadrant.originRadius .axial ell)
    (RegularizedIncidenceQuadrant.originRadius .polar ell)) (darbouxGamma (multipoleL ell)+1)
  have hr := le_max_left (RegularizedIncidenceQuadrant.originRadius .axial ell)
    (RegularizedIncidenceQuadrant.originRadius .polar ell)
  have hz := le_max_right (RegularizedIncidenceQuadrant.originRadius .axial ell)
    (RegularizedIncidenceQuadrant.originRadius .polar ell)
  dsimp [radius]
  constructor <;> linarith

theorem radius_gamma (ell : ℕ) : darbouxGamma (multipoleL ell)+1 < radius ell := by
  have h := le_max_right (max (RegularizedIncidenceQuadrant.originRadius .axial ell)
    (RegularizedIncidenceQuadrant.originRadius .polar ell)) (darbouxGamma (multipoleL ell)+1)
  dsimp [radius]
  linarith

theorem radius_one (ell : ℕ) : 1 ≤ radius ell := by
  have h0 : 1 ≤ RegularizedIncidenceQuadrant.originRadius .axial ell := le_max_left _ _
  exact h0.trans (radius_origins ell).1.le

/-- Automatic nonzero frequency and BOTH normalized Darboux factors,
including all closed-quarter axes above the explicit radius. -/
theorem automatic_guards (ell : ℕ) (hell : 2 ≤ ell) {k : ℂ} (hk : radius ell ≤ ‖k‖) :
    -I*k ≠ 0 ∧ (darbouxGamma (multipoleL ell):ℂ)+(-I*k) ≠ 0 ∧
      (darbouxGamma (multipoleL ell):ℂ)-(-I*k) ≠ 0 := by
  let γ := darbouxGamma (multipoleL ell)
  let s := -I*k
  have hγ : 0 < γ := exterior_parity_gamma_positive ell hell
  have hsn : ‖s‖=‖k‖ := by simp only [s,norm_mul,norm_neg,norm_I,one_mul]
  have hbig : γ < ‖s‖ := by rw [hsn]; have := radius_gamma ell; dsimp [γ]; linarith
  have hγn : ‖(γ:ℂ)‖=γ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hγ]
  refine ⟨norm_pos_iff.mp (lt_trans hγ hbig),?_,?_⟩
  · intro he
    have hs : s= -(γ:ℂ) := by change (γ:ℂ)+s=0 at he; linear_combination he
    rw [hs,norm_neg,hγn] at hbig
    exact (lt_irrefl γ) hbig
  · intro he
    have hs : s=(γ:ℂ) := by change (γ:ℂ)-s=0 at he; linear_combination -he
    rw [hs,hγn] at hbig
    exact (lt_irrefl γ) hbig

theorem strict_factors {σ : ℝ} {s : ℂ} (hd : s ∈ rayDampingDomain σ) (γ : ℝ) :
    (γ:ℂ)+s ≠ 0 ∧ (γ:ℂ)-s ≠ 0 := by
  refine ⟨?_,exterior_parity_strict_factor hd γ⟩
  intro he
  apply exterior_parity_strict_factor hd (-γ)
  push_cast
  linear_combination -he

end RWZ.RegularizedIncidenceParity
