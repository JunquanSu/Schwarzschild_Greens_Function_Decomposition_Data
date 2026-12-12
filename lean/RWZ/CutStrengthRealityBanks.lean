import RWZ.CutStrengthRealityIntegrals

namespace RWZ
open Set Filter MeasureTheory Complex ExteriorJost
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000

theorem cut_reality_damping_conjugate (s : ℂ) (σ : ℝ) :
    damping (conj s) (-σ) = conj (damping s σ) := by
  simp [damping,cut_reality_speed_conjugate]

/-- Both actual outgoing rows, including the spatial derivative's
conjugated ray Jacobian. Valid throughout the closed damping domain. -/
theorem cut_reality_outgoing_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    outgoingJost p ell h (-σ) (conj s) t = conj (outgoingJost p ell h σ s t) ∧
      outgoingPrime p ell h (-σ) (conj s) t = conj (outgoingPrime p ell h σ s t) := by
  have hp : rayPotential p ell h (-σ) = fun u => conj (rayPotential p ell h σ u) :=
    funext (cut_reality_ray_potential_conjugate p ell hh σ)
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hz := damping_ne_zero hs hσ
  constructor
  · unfold outgoingJost
    rw [hp,cut_reality_damping_conjugate,cut_reality_wave_conjugate hi hc hd hz]
    simp [←Complex.exp_conj]
  · unfold outgoingPrime
    rw [hp,cut_reality_damping_conjugate,cut_reality_wave_prime_conjugate hi hc hd hz,
      cut_reality_speed_conjugate]
    simp [←Complex.exp_conj]

theorem cut_reality_right_ray_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    RightJost.value p ell σ s X = outgoingJost p ell X σ s 0 ∧
      RightJost.first p ell σ s X = outgoingPrime p ell X σ s 0 := by
  have hp : exteriorRayPoint X 0 σ 0 = (X:ℂ) := by simp [exteriorRayPoint]
  constructor
  · have he := spatial_jost_ray p ell X σ 0 s
    rwa [hp] at he
  · have he := (spatial_jost_derivative_ray p ell hell hX hσ hs hd 0).deriv
    rwa [hp] at he

theorem cut_reality_right_state_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    RightJost.value p ell (-σ) (conj s) X = conj (RightJost.value p ell σ s X) ∧
      RightJost.first p ell (-σ) (conj s) X = conj (RightJost.first p ell σ s X) := by
  have hm := cut_reality_right_ray_state p ell hell (RightJost.opposite_direction hσ)
    (show conj s ≠ 0 by simpa using hs) (show 0 ≤ (damping (conj s) (-σ)).re by
      rw [cut_reality_damping_conjugate,Complex.conj_re]; exact hd) hX
  have hp := cut_reality_right_ray_state p ell hell hσ hs hd hX
  have hc := cut_reality_outgoing_conjugate p ell hell hX hσ hs hd 0
  exact ⟨by rw [hm.1,hp.1]; exact hc.1,by rw [hm.2,hp.2]; exact hc.2⟩

theorem cut_reality_real_bank_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ s X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0) (hX : 0 < X) :
    RightJost.value p ell (-σ) (s:ℂ) X = conj (RightJost.value p ell σ (s:ℂ) X) ∧
      RightJost.first p ell (-σ) (s:ℂ) X = conj (RightJost.first p ell σ (s:ℂ) X) := by
  simpa only [Complex.conj_ofReal] using cut_reality_right_state_conjugate p ell hell hσ
    (Complex.ofReal_ne_zero.mpr hs) (by rw [RightJost.real_parameter_damping]) hX

end RWZ
