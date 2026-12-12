import RWZ.BesselBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Explicit real energy comparison; no asymptotic or Bessel bound is a premise.
The comparison is proved by the derivative mean-value theorem for an integrating
factor. Source: pinned mathlib InnerProductSpace/Calculus and Deriv/MeanValue. -/
namespace RWZ
open Complex Filter Set
open scoped Topology InnerProductSpace

noncomputable def besselBoundsEnergy (q p : ℂ) : ℝ := ‖q‖ ^ 2 + ‖p‖ ^ 2

theorem bessel_bounds_energy_nonneg (q p : ℂ) : 0 ≤ besselBoundsEnergy q p := by
  unfold besselBoundsEnergy
  positivity

theorem bessel_bounds_inner_energy (q p : ℂ) :
    2 * ⟪p, q⟫_ℝ ≤ besselBoundsEnergy q p := by
  have h := real_inner_le_norm p q
  have hsq := sq_nonneg (‖q‖ - ‖p‖)
  unfold besselBoundsEnergy
  nlinarith

theorem bessel_bounds_energy_hasDerivAt {q p : ℝ → ℂ} {x : ℝ} {r : ℂ}
    (hq : HasDerivAt q (p x) x) (hp : HasDerivAt p r x) :
    HasDerivAt (fun t => besselBoundsEnergy (q t) (p t))
      (2 * ⟪q x, p x⟫_ℝ + 2 * ⟪p x, r⟫_ℝ) x :=
  hq.norm_sq.add hp.norm_sq

theorem bessel_bounds_oscillatory_energy_deriv {q p : ℝ → ℂ} {x a : ℝ}
    (hq : HasDerivAt q (p x) x)
    (hp : HasDerivAt p (-q x + a • q x) x) :
    HasDerivAt (fun t => besselBoundsEnergy (q t) (p t))
      (2 * a * ⟪p x, q x⟫_ℝ) x := by
  convert bessel_bounds_energy_hasDerivAt hq hp using 1
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm (q x) (p x)]
  ring

/-- Both real state rows are controlled by the actual finite anchor at y=1. -/
theorem bessel_bounds_ray_energy_comparison {q p : ℝ → ℂ}
    (hq : ∀ x, 1 ≤ x → HasDerivAt q (p x) x)
    (hp : ∀ x, 1 ≤ x → HasDerivAt p (-q x + (3 / (4 * x ^ 2) : ℝ) • q x) x)
    {y : ℝ} (hy : 1 ≤ y) :
    besselBoundsEnergy (q y) (p y) ≤
      Real.exp (3 / 4) * besselBoundsEnergy (q 1) (p 1) := by
  let E : ℝ → ℝ := fun x => besselBoundsEnergy (q x) (p x)
  let D : ℝ → ℝ := fun x => 2 * (3 / (4 * x ^ 2)) * ⟪p x, q x⟫_ℝ
  let F : ℝ → ℝ := fun x => Real.exp (3 / (4 * x)) * E x
  let G : ℝ → ℝ := fun x => Real.exp (3 / (4 * x)) *
    (D x - (3 / (4 * x ^ 2)) * E x)
  have hE (x : ℝ) (hx : 1 ≤ x) : HasDerivAt E (D x) x :=
    bessel_bounds_oscillatory_energy_deriv (hq x hx) (hp x hx)
  have hF (x : ℝ) (hx : 1 ≤ x) : HasDerivAt F (G x) x := by
    have hn : x ≠ 0 := by linarith
    have hg0 : HasDerivAt (fun t : ℝ => 3 / (4 * t)) (-3 / (4 * x ^ 2)) x := by
      convert ((hasDerivAt_id x).inv hn).const_mul (3 / 4 : ℝ) using 1 <;>
        dsimp <;> simp only [div_eq_mul_inv, mul_inv_rev, inv_pow] <;> ring
    have hg := hg0.exp
    convert hg.mul (hE x hx) using 1
    dsimp [F, G]
    field_simp
    ring
  have hG (x : ℝ) (hx : 1 ≤ x) : G x ≤ 0 := by
    have ha : 0 ≤ (3 / (4 * x ^ 2) : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left (bessel_bounds_inner_energy (q x) (p x)) ha
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
    dsimp [D, E] at *
    nlinarith
  have hanti : AntitoneOn F (Ici 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hG x (interior_subset hx))
  have hmem1 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := by simp
  have hle := hanti hmem1 hy hy
  have hOne : F 1 = Real.exp (3 / 4) * E 1 := by simp [F]
  have hExp : 1 ≤ Real.exp (3 / (4 * y)) := Real.one_le_exp (by positivity)
  have hNon := bessel_bounds_energy_nonneg (q y) (p y)
  have hEF : E y ≤ F y := by
    dsimp [F]
    nlinarith
  exact hEF.trans (hle.trans_eq hOne)

/-- Finite-distance propagation; the coefficient bound is local on the path. -/
theorem bessel_bounds_horizontal_energy_comparison {q p : ℝ → ℂ} {V : ℝ → ℂ}
    {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ x ∈ Icc 0 a, HasDerivAt q (p x) x)
    (hp : ∀ x ∈ Icc 0 a, HasDerivAt p (V x * q x) x)
    (hV : ∀ x ∈ Icc 0 a, ‖V x‖ ≤ 2) :
    besselBoundsEnergy (q a) (p a) ≤
      Real.exp (3 * a) * besselBoundsEnergy (q 0) (p 0) := by
  let E : ℝ → ℝ := fun x => besselBoundsEnergy (q x) (p x)
  let D : ℝ → ℝ := fun x => 2 * ⟪q x, p x⟫_ℝ + 2 * ⟪p x, V x * q x⟫_ℝ
  let F : ℝ → ℝ := fun x => Real.exp (-3 * x) * E x
  let G : ℝ → ℝ := fun x => Real.exp (-3 * x) * (D x - 3 * E x)
  have hE (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt E (D x) x :=
    bessel_bounds_energy_hasDerivAt (hq x hx) (hp x hx)
  have hF (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt F (G x) x := by
    convert ((((hasDerivAt_id x).const_mul (-3)).exp).mul (hE x hx)) using 1
    dsimp [F, G]
    ring
  have hG (x : ℝ) (hx : x ∈ Icc 0 a) : G x ≤ 0 := by
    have h1 := real_inner_le_norm (q x) (p x)
    have h2 := real_inner_le_norm (p x) (V x * q x)
    rw [norm_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right (hV x hx) (norm_nonneg (q x))
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (p x))
    have hsq := sq_nonneg (‖q x‖ - ‖p x‖)
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
    dsimp [D, E, besselBoundsEnergy] at *
    nlinarith
  have hanti : AntitoneOn F (Icc 0 a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hG x (interior_subset hx))
  have hle := hanti (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha⟩)
    (show a ∈ Icc 0 a from ⟨ha, le_rfl⟩) ha
  have hmult := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (3 * a)))
  have hcancel : Real.exp (3 * a) * Real.exp (-3 * a) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  dsimp only [F] at hmult
  rw [← mul_assoc, hcancel, one_mul] at hmult
  simpa [E] using hmult

end RWZ
