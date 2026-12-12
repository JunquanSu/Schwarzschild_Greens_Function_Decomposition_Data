import RWZ.ExteriorJostReal
import RWZ.ExteriorJostHolomorphy

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem zero_term (z : ℂ) (n : ℕ) (x : ℝ) : term (fun _ => 0) z (n+1) x = 0 := by
  simp only [term,mul_zero,zero_mul,integral_zero]

theorem zero_envelope (z : ℂ) (x : ℝ) : envelope (fun _ => 0) z x = 1 := by
  have hn (n : ℕ) (hn : n ≠ 0) : term (fun _ => 0) z n x = 0 := by
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n => exact zero_term z n x
  exact (tsum_eq_single 0 hn).trans rfl

theorem zero_flux (z : ℂ) (x : ℝ) : flux (fun _ => 0) z x = 0 := by
  simp only [flux,density,zero_mul,mul_zero,integral_zero]

theorem zero_wave (z : ℂ) (x : ℝ) : wave (fun _ => 0) z x = Complex.exp (z*(x:ℂ)) := by
  simp only [wave,zero_envelope,mul_one]

theorem zero_wave_prime (z : ℂ) (x : ℝ) :
    wavePrime (fun _ => 0) z x = z*Complex.exp (z*(x:ℂ)) := by
  simp only [wavePrime,zero_envelope,zero_flux,mul_one,add_zero,mul_comm]

/-- The physical input used above is nonzero: this checks the actual
RW/Z real trace, rather than relying only on the free control. -/
theorem physical_ray_nonzero_at_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (σ : ℝ) : rayPotential p ell h σ 0 ≠ 0 := by
  have hq := (physical_potential_properties p ell hell).2.2 h
  have he : exteriorRayPoint h 0 σ (-(0:ℝ)) = (h:ℂ) := by simp [exteriorRayPoint]
  rw [rayPotential,he,exterior_potential_real p ell hell h hh]
  exact neg_ne_zero.mpr (by exact_mod_cast hq.ne')

theorem closed_damping_control {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (damping (1:ℂ) σ).re = 0 := by
  rcases hσ with rfl|rfl <;> norm_num [damping,speed]

end RWZ.ExteriorJost
