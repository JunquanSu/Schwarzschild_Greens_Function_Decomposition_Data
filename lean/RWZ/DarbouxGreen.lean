import RWZ.Darboux

/-! Inhomogeneous Darboux identities, including the local source term.
Existing Darboux.lean treats homogeneous radial waves. These statements
derive the forced equation and the identity operator in the resolvent
transfer. They do not assume existence of a whole-line inverse or its
continued exceptional-frequency value. -/
namespace RWZ

noncomputable def darbouxAdjointWave (U f : ℝ → ℂ) (X : ℝ) : ℂ :=
  -deriv f X+U X*f X

theorem darboux_forced_wave_derivative (U f j : ℝ → ℂ) (γ k : ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((U X^2-deriv U X-γ^2-k^2)*f X+j X) X) (X : ℝ) :
    HasDerivAt (darbouxWave U f)
      ((U X^2-γ^2-k^2)*f X+U X*deriv f X+j X) X := by
  have h := (hfdd X).add ((hU X).mul (hf X))
  convert h using 1 <;> dsimp [darbouxWave] <;> ring

theorem darboux_forced_wave_equation (U f j : ℝ → ℂ) (γ k : ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hj : ∀ X, HasDerivAt j (deriv j X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((U X^2-deriv U X-γ^2-k^2)*f X+j X) X) (X : ℝ) :
    HasDerivAt (deriv (darbouxWave U f))
      ((U X^2+deriv U X-γ^2-k^2)*darbouxWave U f X+
        darbouxWave U j X) X := by
  have he : deriv (darbouxWave U f) =
      (fun X => (U X^2-γ^2-k^2)*f X+U X*deriv f X+j X) :=
    funext (fun X => (darboux_forced_wave_derivative U f j γ k hU hf hfdd X).deriv)
  rw [he]
  have hs : HasDerivAt (fun x => U x^2-γ^2-k^2)
      (deriv U X*U X+U X*deriv U X) X := by
    convert ((((hU X).mul (hU X)).sub_const (γ^2)).sub_const (k^2)) using 1
    funext x
    ring
  have h := ((hs.mul (hf X)).add ((hU X).mul (hfdd X))).add (hj X)
  convert h using 1 <;> dsimp [darbouxWave] <;> ring

theorem darboux_adjoint_derivative (U f : ℝ → ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (deriv (deriv f) X) X) (X : ℝ) :
    HasDerivAt (darbouxAdjointWave U f)
      (-deriv (deriv f) X+deriv U X*f X+U X*deriv f X) X := by
  convert (hfdd X).neg.add ((hU X).mul (hf X)) using 1 <;>
    dsimp [darbouxAdjointWave] <;> ring

/-- D B=C-L_+ on an actual twice differentiable source. -/
theorem darboux_source_factorization (U f : ℝ → ℂ) (γ k : ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (deriv (deriv f) X) X) (X : ℝ) :
    darbouxWave U (darbouxAdjointWave U f) X+deriv (deriv f) X-
      (U X^2+deriv U X-γ^2-k^2)*f X = (γ^2+k^2)*f X := by
  unfold darbouxWave
  rw [(darboux_adjoint_derivative U f hU hf hfdd X).deriv]
  dsimp [darbouxAdjointWave]
  ring

/-- If g solves L_-g=Bf, then (Dg+f)/C solves L_+h=f. The explicit
f is the identity operator, hence the +delta contact term in the kernel.
Only the defining input equation is assumed, never the output equation. -/
theorem darboux_green_source_equation (U f g : ℝ → ℂ) (γ k : ℂ)
    (hC : γ^2+k^2 ≠ 0)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (deriv (deriv f) X) X)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgdd : ∀ X, HasDerivAt (deriv g)
      ((U X^2-deriv U X-γ^2-k^2)*g X+darbouxAdjointWave U f X) X)
    (X : ℝ) :
    let h := fun X => (darbouxWave U g X+f X)/(γ^2+k^2)
    deriv (deriv h) X-(U X^2+deriv U X-γ^2-k^2)*h X = f X := by
  let j := darbouxAdjointWave U f
  have hj : ∀ x, HasDerivAt j (deriv j x) x := by
    intro x
    exact (darboux_adjoint_derivative U f hU hf hfdd x).differentiableAt.hasDerivAt
  have hd := darboux_forced_wave_derivative U g j γ k hU hg hgdd
  have hdd := darboux_forced_wave_equation U g j γ k hU hg hj hgdd X
  have he : deriv (fun X => (darbouxWave U g X+f X)/(γ^2+k^2)) =
      (fun X => (deriv (darbouxWave U g) X+deriv f X)/(γ^2+k^2)) := by
    funext x
    exact (((hd x).differentiableAt.hasDerivAt.add (hf x)).div_const _).deriv
  dsimp only
  rw [he, ((hdd.add (hfdd X)).div_const (γ^2+k^2)).deriv]
  have hs := darboux_source_factorization U f γ k hU hf hfdd X
  dsimp [j] at *
  field_simp [hC]
  linear_combination hs

/-- The same source identity for the actual two Schwarzschild potentials.
No potential factorization or transformed equation is a caller premise. -/
theorem physical_darboux_green_source_equation {L : ℝ} (hL : 6 ≤ L)
    (k : ℂ) (f g : ℝ → ℂ) (hC : (darbouxGamma L:ℂ)^2+k^2 ≠ 0)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (deriv (deriv f) X) X)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgdd : ∀ X, HasDerivAt (deriv g)
      (((physicalRW L X:ℂ)-k^2)*g X+
        darbouxAdjointWave (physicalDarbouxU L) f X) X) (X : ℝ) :
    let h := fun X => (darbouxWave (physicalDarbouxU L) g X+f X)/
      ((darbouxGamma L:ℂ)^2+k^2)
    deriv (deriv h) X+(k^2-(physicalZerilli ((L-2)/2) X:ℂ))*h X = f X := by
  have hU : ∀ x, HasDerivAt (physicalDarbouxU L)
      (deriv (physicalDarbouxU L) x) x :=
    fun x => (physical_darboux_complex_derivative hL x).differentiableAt.hasDerivAt
  have hgd : ∀ x, HasDerivAt (deriv g)
      ((physicalDarbouxU L x^2-deriv (physicalDarbouxU L) x-
        (darbouxGamma L:ℂ)^2-k^2)*g x+
        darbouxAdjointWave (physicalDarbouxU L) f x) x := by
    intro x
    rw [←(physical_darboux_complex_factorization hL x).1]
    exact hgdd x
  have h := darboux_green_source_equation (physicalDarbouxU L) f g
    (darbouxGamma L) k hC hU hf hfdd hg hgd X
  dsimp only at h ⊢
  rw [(physical_darboux_complex_factorization hL X).2]
  linear_combination h

end RWZ
