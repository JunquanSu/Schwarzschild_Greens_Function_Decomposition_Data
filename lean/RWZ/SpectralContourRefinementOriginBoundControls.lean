import RWZ.SpectralContourRefinementOriginBound

namespace RWZ.SpectralContourRefinement
open Set Complex Finset ActualFiniteSpectralContour
open scoped BigOperators

theorem known_left_shell_nonzero :
    hEdge (fun _ : ℂ => (1:ℂ)) (-1) 0 1 (-1)-hEdge (fun _ : ℂ => (1:ℂ)) (-1) 0 1 1+
      (-I)*vEdge (fun _ : ℂ => (1:ℂ)) (-1) 1 (-1) 1= -2*I := by
  norm_num [hEdge,vEdge,intervalIntegral.integral_const]
  ring

theorem known_left_shell_norm : ‖(-2:ℂ)*I‖=(2:ℝ) := by norm_num [norm_mul]

theorem known_upper_imaginary_fourier (r T : ℝ) :
    ‖Complex.exp (-I*((r:ℂ)*I)*(T:ℂ))‖=Real.exp (r*T) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem known_euclidean_not_coordinate_radius : ‖(1:ℂ)+I‖>(1:ℝ) := by
  rw [Complex.norm_def]
  norm_num [Complex.normSq_apply]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h0 := Real.sqrt_nonneg (2:ℝ)
  nlinarith

theorem known_uniform_radius_is_positive (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ρ C : ℝ,0<ρ ∧ 0<C := by
  obtain ⟨ρ,C,hρ,hC,_⟩ := actual_full_named_origin_bound p ell hell T X Y
  exact ⟨ρ,C,hρ,hC⟩

end RWZ.SpectralContourRefinement
