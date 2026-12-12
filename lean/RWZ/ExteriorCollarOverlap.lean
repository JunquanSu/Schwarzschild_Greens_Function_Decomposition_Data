import RWZ.ExteriorCollarSpaceInfinity

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def horizontalReflect (p : Parity) (ell : ℕ) (eta sig B : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (s*base 0 B sig)*spatialJost p ell eta sig s (base (-x) B sig)

theorem horizontal_reflect_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig B x : ℝ} {s : ℂ} (hx : x < 0) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    HasDerivAt (horizontalReflect p ell eta sig B s)
      (-Complex.exp (s*base 0 B sig)*deriv (spatialJost p ell eta sig s) (base (-x) B sig)) x := by
  have hc : HasDerivAt (fun y : ℝ => base (-y) B sig) (-1:ℂ) x := by
    simpa [base] using
      ((hasDerivAt_id x).neg.ofReal_comp.add_const ((sig*B:ℝ)*Complex.I))
  have hf := (spatial_jost_holomorphic p ell hell heta hsig hs hd _
    (base_mem_domain (neg_pos.mpr hx) hB hsig)).differentiableAt.hasDerivAt
  have he := (hf.scomp x hc).const_mul (Complex.exp (s*base 0 B sig))
  convert he using 1
  simp only [neg_one_smul]
  ring

theorem horizontal_reflect_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig B x : ℝ} {s : ℂ} (hx : x < 0) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    HasDerivAt (deriv (horizontalReflect p ell eta sig B s))
      ((s^2+exteriorPotential p ell (base (-x) B sig))*horizontalReflect p ell eta sig B s x) x := by
  have heq : deriv (horizontalReflect p ell eta sig B s) =ᶠ[𝓝 x]
      (fun y => -Complex.exp (s*base 0 B sig)*deriv (spatialJost p ell eta sig s) (base (-y) B sig)) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (horizontal_reflect_derivative p ell hell hy hB heta hsig hs hd).deriv
  have hc : HasDerivAt (fun y : ℝ => base (-y) B sig) (-1:ℂ) x := by
    simpa [base] using
      ((hasDerivAt_id x).neg.ofReal_comp.add_const ((sig*B:ℝ)*Complex.I))
  have ho := spatial_jost_ode p ell hell (base_mem_domain (neg_pos.mpr hx) hB hsig) heta hsig hs hd
  have he := ((ho.scomp x hc).const_mul (-Complex.exp (s*base 0 B sig))).congr_of_eventuallyEq heq
  convert he using 1
  simp only [neg_one_smul,horizontalReflect]
  ring

theorem horizontal_reflect_phase (B sig x : ℝ) (s : ℂ) :
    Complex.exp (s*base 0 B sig)*Complex.exp (-s*base (-x) B sig) = Complex.exp (s*(x:ℂ)) := by
  rw [←Complex.exp_add]
  congr 1
  unfold base
  push_cast
  ring

theorem horizontal_reflect_units (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig B : ℝ} {s : ℂ} (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    Tendsto (fun x => horizontalReflect p ell eta sig B s x/Complex.exp (s*(x:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun x => deriv (horizontalReflect p ell eta sig B s) x/(s*Complex.exp (s*(x:ℂ)))) atBot (𝓝 1) := by
  have hrows := horizontal_unit_rows p ell hell hB heta hsig hs hd
  constructor
  · apply (hrows.1.comp tendsto_neg_atBot_atTop).congr'
    filter_upwards [] with x
    rw [horizontalReflect,←horizontal_reflect_phase B sig x s]
    field_simp <;> ring
  · apply (hrows.2.comp tendsto_neg_atBot_atTop).congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    rw [(horizontal_reflect_derivative p ell hell hx hB heta hsig hs hd).deriv,
      ←horizontal_reflect_phase B sig x s]
    field_simp <;> ring

/-- A continuous GLOBAL coefficient for halfline uniqueness is made
from actual exterior values by clamping only outside the working
halfline. No extension of an unknown solution is assumed. -/
theorem horizontal_clamped_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {d : ℝ} (hd : 0 < d) (B sig : ℝ) (s : ℂ) :
    Continuous (fun x : ℝ => s^2+exteriorPotential p ell (base (max (-x) d) B sig)) := by
  apply continuous_const.add
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpoint : base (max (-x) d) B sig ∈ exteriorAnalyticDomain := by
    left
    change 0 < (base (max (-x) d) B sig).re
    simpa [base] using hd.trans_le (le_max_right (-x) d)
  exact ContinuousAt.comp (f := fun y : ℝ => base (max (-y) d) B sig)
    (exterior_potential_analytic p ell hell _ hpoint).continuousAt (by unfold base; fun_prop)

/-- Concrete physical open-overlap identification. Both paths are
constructed, satisfy the actual ODE, and have BOTH derived endpoint
rows. Endpoint uniqueness is invoked only in Re s>0. -/
theorem spatial_tilt_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig B h : ℝ} {s : ℂ} (hh : 0 < h) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s eta sig).re) (hd0 : 0 ≤ (damping s 0 sig).re) :
    spatialJost p ell eta sig s (base h B sig) = spatialJost p ell 0 sig s (base h B sig) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have he0 : |(0:ℝ)| ≤ 1/4 := by norm_num
  let d := h/2
  have hdpos : 0 < d := by dsimp [d]; positivity
  let a := fun x : ℝ => s^2+exteriorPotential p ell (base (max (-x) d) B sig)
  have ha : Continuous a := horizontal_clamped_continuous p ell hell hdpos B sig s
  have heq (x : ℝ) (hx : x < -d) : a x = s^2+exteriorPotential p ell (base (-x) B sig) := by
    dsimp [a]
    rw [max_eq_left (by linarith)]
  have hneg (x : ℝ) (hx : x < -d) : x < 0 := by linarith
  have hrows := horizontal_reflect_units p ell hell hB heta hsig hs0 hd
  have hrows0 := horizontal_reflect_units p ell hell hB he0 hsig hs0 hd0
  have he := ExteriorJost.left_unit_state_unique ha (-d) s hs
    (f := horizontalReflect p ell eta sig B s) (g := horizontalReflect p ell 0 sig B s)
    (fun x hx => (horizontal_reflect_derivative p ell hell (hneg x hx) hB heta hsig hs0 hd).differentiableAt.hasDerivAt)
    (fun x hx => by rw [heq x hx]; exact horizontal_reflect_ode p ell hell (hneg x hx) hB heta hsig hs0 hd)
    (fun x hx => (horizontal_reflect_derivative p ell hell (hneg x hx) hB he0 hsig hs0 hd0).differentiableAt.hasDerivAt)
    (fun x hx => by rw [heq x hx]; exact horizontal_reflect_ode p ell hell (hneg x hx) hB he0 hsig hs0 hd0)
    hrows.1 hrows.2 hrows0.1 hrows0.2
  have hhx : -h < -d := by dsimp [d]; linarith
  have hv := he hhx
  simp only [horizontalReflect,neg_neg] at hv
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hv

end RWZ.ExteriorCollar
