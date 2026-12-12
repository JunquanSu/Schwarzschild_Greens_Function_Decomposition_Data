import RWZ.ComplexHorizonClassical

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

/-- Local Frobenius sums need an identification theorem on a LEFT half-line,
not a fictitious assumption that their power series solves the ODE globally. -/
theorem complex_scalar_ode_initial_unique_left {a : ℝ → ℂ} (ha : Continuous a)
    {f g : ℝ → ℂ} (M : ℝ)
    (hfd : ∀ X < M, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X < M, HasDerivAt (deriv f) (a X*f X) X)
    (hgd : ∀ X < M, HasDerivAt g (deriv g X) X)
    (hgdd : ∀ X < M, HasDerivAt (deriv g) (a X*g X) X)
    (X0 : ℝ) (hX0 : X0 < M) (h0 : f X0 = g X0) (h1 : deriv f X0 = deriv g X0) :
    EqOn f g (Iio M) := by
  let F : ℝ → ℂ × ℂ := fun X => (f X,deriv f X)
  let G : ℝ → ℂ × ℂ := fun X => (g X,deriv g X)
  let v : ℝ → (ℂ × ℂ) → (ℂ × ℂ) := fun X s => (s.2,a X*s.1)
  intro X hX
  let A := min X X0-1
  have hA0 : A < X0 := by dsimp [A]; linarith [min_le_right X X0]
  have hAX : A < X := by dsimp [A]; linarith [min_le_left X X0]
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (ha.norm.continuousOn (s := Icc A M))
  have hv : ∀ Y ∈ Ioo A M, LipschitzOnWith ⟨1+max B 0,by positivity⟩ (v Y) univ := by
    intro Y hY
    have hBY : ‖a Y‖ ≤ B := hB (mem_image_of_mem (fun Y => ‖a Y‖) (Ioo_subset_Icc_self hY))
    exact (complex_horizon_linear_lipschitz (le_max_right B 0) (hBY.trans (le_max_left B 0))).lipschitzOnWith
  have hF (Y : ℝ) (hY : Y ∈ Ioo A M) : HasDerivAt F (v Y (F Y)) Y :=
    (hfd Y hY.2).prodMk (hfdd Y hY.2)
  have hG (Y : ℝ) (hY : Y ∈ Ioo A M) : HasDerivAt G (v Y (G Y)) Y :=
    (hgd Y hY.2).prodMk (hgdd Y hY.2)
  have he := ODE_solution_unique_of_mem_Ioo hv (show X0 ∈ Ioo A M from ⟨hA0,hX0⟩)
    (fun Y hY => ⟨hF Y hY,mem_univ _⟩) (fun Y hY => ⟨hG Y hY,mem_univ _⟩)
    (Prod.ext h0 h1) (show X ∈ Ioo A M from ⟨hAX,hX⟩)
  exact congrArg Prod.fst he

theorem complex_horizon_in_ode_unique_left {z : ℂ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hs : potentialMass V < ‖z‖) (hVc : Continuous V)
    (M : ℝ) (hfd : ∀ X < M, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X < M, HasDerivAt (deriv f) ((z^2+(V X:ℂ))*f X) X)
    (hfunit : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    EqOn f (complexHorizonIN V z) (Iio M) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let H := complexHorizonIN V z
  have hHd (X : ℝ) : HasDerivAt H (deriv H X) X := by
    have hh := complex_horizon_in_derivative hz.le hz0 hV hs hVc X
    rw [←hh.deriv] at hh
    exact hh
  have hHdd := complex_horizon_in_second_derivative hz.le hz0 hV hs hVc
  have hHunit := complex_horizon_in_unit_boundary hz.le hz0 hV hs
  have hHpunit := complex_horizon_in_derivative_unit_boundary hz.le hz0 hV hs hVc
  have hfzero : Tendsto f atBot (𝓝 0) := by
    apply complex_horizon_normalized_decay hz one_ne_zero
    simpa using hfunit
  have hfpzero := complex_horizon_normalized_decay hz hz0 hfpunit
  have hHzero : Tendsto H atBot (𝓝 0) := by
    apply complex_horizon_normalized_decay hz one_ne_zero
    simpa using hHunit
  have hHpzero := complex_horizon_normalized_decay hz hz0 hHpunit
  let W : ℝ → ℂ := fun X => deriv f X*H X-f X*deriv H X
  have hWd (X : ℝ) (hX : X < M) : HasDerivAt W 0 X := by
    have hd := ((hfdd X hX).mul (hHd X)).sub ((hfd X hX).mul (hHdd X))
    convert hd using 1
    dsimp [H]
    ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hfpzero.mul hHzero).sub (hfzero.mul hHpzero)
  have hWzero (X : ℝ) (hX : X < M) : W X = 0 := by
    have hc (Y : ℝ) (hY : Y < M) : W Y = W X :=
      isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
        (fun Y hY => (hWd Y hY).differentiableAt.differentiableWithinAt)
        (fun Y hY => (hWd Y hY).deriv) hY hX
    have hl : Tendsto W atBot (𝓝 (W X)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot M] with Y hY
      exact (hc Y hY).symm
    exact tendsto_nhds_unique hl hWlim
  obtain ⟨X0,hXM,hX0⟩ := ((eventually_lt_atBot M).and
    ((complex_horizon_envelope_atBot hz.le hz0 hV hs).eventually_ne one_ne_zero)).exists
  have hHne : H X0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hX0
  let c := f X0/H X0
  have hc0 : f X0 = c*H X0 := by dsimp [c]; field_simp
  have hc1 : deriv f X0 = c*deriv H X0 := by
    dsimp [c]
    field_simp
    exact sub_eq_zero.mp (hWzero X0 hXM)
  let g : ℝ → ℂ := fun X => c*H X
  have hgd' (X : ℝ) : HasDerivAt g (c*deriv H X) X := (hHd X).const_mul c
  have hgd (X : ℝ) : HasDerivAt g (deriv g X) X := by rw [(hgd' X).deriv]; exact hgd' X
  have hgdd (X : ℝ) : HasDerivAt (deriv g) ((z^2+(V X:ℂ))*g X) X := by
    have he : deriv g = fun Y => c*deriv H Y := funext (fun Y => (hgd' Y).deriv)
    rw [he]
    convert (hHdd X).const_mul c using 1
    dsimp [g]
    ring
  have hfg : EqOn f g (Iio M) := complex_scalar_ode_initial_unique_left (by fun_prop) M hfd hfdd
    (fun X _ => hgd X) (fun X _ => hgdd X) X0 hXM hc0 (by rw [(hgd' X0).deriv]; exact hc1)
  have hqlim : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 c) := by
    have ht := hHunit.const_mul c
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot M] with X hX
    rw [hfg hX]
    dsimp [g,H,complexHorizonIN]
    field_simp
    <;> ring
  have hc : c = 1 := tendsto_nhds_unique hqlim hfunit
  intro X hX
  rw [hfg hX]
  change c*H X = complexHorizonIN V z X
  rw [hc,one_mul]

theorem physical_complex_horizon_unique_left (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (z : ℂ) (hz : 0 < z.re) (hs : potentialMass (physicalPotential p ell) < ‖z‖)
    (M : ℝ) {f : ℝ → ℂ} (hfd : ∀ X < M, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X < M, HasDerivAt (deriv f) ((z^2+(physicalPotential p ell X:ℂ))*f X) X)
    (hfunit : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    EqOn f (complexHorizonIN (physicalPotential p ell) z) (Iio M) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact complex_horizon_in_ode_unique_left hz hi hs hc M hfd hfdd hfunit hfpunit
end RWZ
