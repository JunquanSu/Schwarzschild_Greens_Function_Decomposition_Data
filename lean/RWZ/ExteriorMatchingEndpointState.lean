import RWZ.ExteriorMatchingEndpointSubinterval
import RWZ.ExteriorMatchingEndpointGeometry

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Metric Complex
open scoped Topology

noncomputable def actualState (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  ExteriorCollar.descentState .axial ell (1/R) B (ExteriorCollar.collarTilt a R) 1 s t
noncomputable def initialPhase (R B : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s*ExteriorCollar.base (1/R) B 1)
noncomputable def endpointFamily (ell : ℕ) (a R B : ℝ) (s : ℂ) : RadialState :=
  Complex.exp (s*matchingPoint R) • actualState ell a R B s (matchingTime R B)

theorem actual_state_rows (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ) {R : ℝ} (hR : 0 < R)
    (s : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (actualState ell a R B s u).1)
      (ExteriorCollar.descentK s 1*(actualState ell a R B s t).2) t ∧
    HasDerivAt (fun u => (actualState ell a R B s u).2)
      (ExteriorCollar.descentK s 1*(actualState ell a R B s t).1+
       ExteriorCollar.descentWeight .axial ell (1/R) B 1 s t*(actualState ell a R B s t).1) t := by
  have he := ExteriorCollar.descent_state_derivative .axial ell hell (one_div_pos.mpr hR)
    B (ExteriorCollar.collarTilt a R) 1 s t
  exact ⟨he.fst,he.snd⟩

theorem actual_state_initial_rows (ell : ℕ) (a R B : ℝ) (s : ℂ) :
    (actualState ell a R B s 0).1/initialPhase R B s = (farUnitState ell (1/R) B (ExteriorCollar.collarTilt a R) s).1 ∧
    (actualState ell a R B s 0).2/initialPhase R B s = (farUnitState ell (1/R) B (ExteriorCollar.collarTilt a R) s).2 := by
  simp only [actualState,ExteriorCollar.descent_initial,ExteriorCollar.farState,farUnitState,initialPhase]
  constructor
  · trivial
  · ring

theorem exact_descent_phase (h B : ℝ) (s : ℂ) (t : ℝ) :
    Complex.exp (-s*ExteriorCollar.base h B 1)*Complex.exp (ExteriorCollar.descentK s 1*(t:ℂ)) =
      Complex.exp (-s*ExteriorCollar.descentPoint h B 1 t) := by
  rw [←Complex.exp_add]
  congr 1
  unfold ExteriorCollar.descentPoint ExteriorCollar.descentK
  ring

theorem endpoint_family_rows (ell : ℕ) (a R B : ℝ) (s : ℂ) :
    (endpointFamily ell a R B s).1 =
      (actualState ell a R B s (matchingTime R B)).1/
        (initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*(matchingTime R B:ℝ))) ∧
    (endpointFamily ell a R B s).2 =
      (actualState ell a R B s (matchingTime R B)).2/
        (initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*(matchingTime R B:ℝ))) := by
  have he := exact_descent_phase (1/R) B s (matchingTime R B)
  rw [matching_descent_point] at he
  have hi : (initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*(matchingTime R B:ℝ)))⁻¹ =
      Complex.exp (s*matchingPoint R) := by
    change (Complex.exp (-s*ExteriorCollar.base (1/R) B 1)*
      Complex.exp (ExteriorCollar.descentK s 1*(matchingTime R B:ℝ)))⁻¹ = _
    rw [he,←Complex.exp_neg]
    congr 1
    ring
  change (Complex.exp (s*matchingPoint R)*(actualState ell a R B s (matchingTime R B)).1 = _) ∧
    (Complex.exp (s*matchingPoint R)*(actualState ell a R B s (matchingTime R B)).2 = _)
  constructor <;> rw [div_eq_mul_inv,hi] <;> ring

theorem initial_phase_inverse_bound {a R B : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hB : ExteriorCollar.farHeight < B)
    (hs : ‖s+(R:ℂ)‖ ≤ a) : ‖(initialPhase R B s)⁻¹‖ ≤ Real.exp (a*B) := by
  have hRp := (ExteriorCollar.collar_tilt_control ha hR).1
  have hre := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
  simp only [Complex.add_re,Complex.ofReal_re] at hre
  have hsr : s.re ≤ 0 := by linarith [(abs_le.mp hre).2]
  have him := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.2.1
  have hB0 : 0 ≤ B := by linarith [ExteriorCollar.far_height_large]
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp him).1 hB0
  have hreal := mul_nonpos_of_nonpos_of_nonneg hsr (le_of_lt (one_div_pos.mpr hRp))
  have hp (h : ℝ) : (s*ExteriorCollar.base h B 1).re = s.re*h-s.im*B := by
    simp [ExteriorCollar.base,Complex.mul_re,Complex.mul_im]
  unfold initialPhase
  rw [show -s*ExteriorCollar.base (1/R) B 1 = -(s*ExteriorCollar.base (1/R) B 1) by ring,
    Complex.exp_neg,inv_inv,Complex.norm_exp,hp]
  exact Real.exp_le_exp.mpr (by linarith)

end RWZ.ExteriorMatchingEndpoint
