import RWZ.DarbouxGreen

namespace RWZ.DarbouxGreenControls

noncomputable def source (x : ℝ) : ℂ := Complex.exp (x:ℂ)

theorem source_derivative (x : ℝ) : HasDerivAt source (source x) x :=
  (Complex.hasDerivAt_exp (x:ℂ)).comp_ofReal

theorem source_deriv : deriv source = source :=
  funext (fun x => (source_derivative x).deriv)

theorem source_adjoint_zero (x : ℝ) :
    darbouxAdjointWave (fun _ => 1) source x = 0 := by
  simp [darbouxAdjointWave,source_deriv]

/-- A nonzero source with Bf=0 makes the identity term indispensable.
Here U=gamma=1, k=0 and both factored radial operators are d²/dX². -/
theorem identity_term_supplies_source (x : ℝ) :
    deriv (deriv (fun X =>
      (darbouxWave (fun _ => 1) (fun _ => 0) X+source X)/(1^2+(0:ℂ)^2))) x =
      source x := by
  have h := darboux_green_source_equation (fun _ => 1) source (fun _ => 0)
    1 0 (by norm_num)
    (fun x => by simpa using hasDerivAt_const x (1:ℂ))
    (fun x => (source_derivative x).differentiableAt.hasDerivAt)
    (fun x => by simpa only [source_deriv] using source_derivative x)
    (fun x => by simpa using hasDerivAt_const x (0:ℂ))
    (fun x => by
      simpa [source_adjoint_zero] using hasDerivAt_const x (0:ℂ)) x
  simpa using h

/-- Removing +f from the very same construction fails at the exact point 0. -/
theorem missing_contact_rejected :
    deriv (deriv (fun X : ℝ =>
      darbouxWave (fun _ => 1) (fun _ => 0) X/(1^2+(0:ℂ)^2))) 0 ≠ source 0 := by
  norm_num [darbouxWave,source]

end RWZ.DarbouxGreenControls
