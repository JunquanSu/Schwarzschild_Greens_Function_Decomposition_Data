import RWZ.ComplexHorizonBoundary
import RWZ.ComplexHorizonUniqueness
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Connected.Clopen

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

theorem complex_horizon_linear_lipschitz {a : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (ha : ‖a‖ ≤ B) :
    LipschitzWith ⟨1+B,by linarith⟩ (fun s : ℂ × ℂ => (s.2,a*s.1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm,Prod.mk_sub_mk,Prod.norm_def,NNReal.coe_mk]
  rw [←mul_sub,norm_mul]
  apply max_le
  · calc
      ‖u.2-v.2‖ ≤ max ‖u.1-v.1‖ ‖u.2-v.2‖ := le_max_right _ _
      _ ≤ (1+B)*max ‖u.1-v.1‖ ‖u.2-v.2‖ := by
        exact le_mul_of_one_le_left (by positivity) (by linarith)
  · calc
      ‖a‖*‖u.1-v.1‖ ≤ B*max ‖u.1-v.1‖ ‖u.2-v.2‖ :=
        mul_le_mul ha (le_max_left _ _) (norm_nonneg _) hB
      _ ≤ (1+B)*max ‖u.1-v.1‖ ‖u.2-v.2‖ := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Global classical uniqueness from local Lipschitz bounds and connectedness.
No boundedness of the potential or nonvanishing of a solution is assumed. -/
theorem complex_scalar_ode_initial_unique {a : ℝ → ℂ} (ha : Continuous a)
    {f g : ℝ → ℂ}
    (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (a X*f X) X)
    (hgd : ∀ X, HasDerivAt g (deriv g X) X)
    (hgdd : ∀ X, HasDerivAt (deriv g) (a X*g X) X)
    (X0 : ℝ) (h0 : f X0 = g X0) (h1 : deriv f X0 = deriv g X0) : f = g := by
  let F : ℝ → ℂ × ℂ := fun X => (f X,deriv f X)
  let G : ℝ → ℂ × ℂ := fun X => (g X,deriv g X)
  let v : ℝ → (ℂ × ℂ) → (ℂ × ℂ) := fun X s => (s.2,a X*s.1)
  have hF (X : ℝ) : HasDerivAt F (v X (F X)) X := (hfd X).prodMk (hfdd X)
  have hG (X : ℝ) : HasDerivAt G (v X (G X)) X := (hgd X).prodMk (hgdd X)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun X => (hF X).continuousAt)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun X => (hG X).continuousAt)
  let S := {X | F X = G X}
  have hSc : IsClosed S := isClosed_eq hFc hGc
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro X hX
    have hb : ∀ᶠ Y in 𝓝 X, ‖a Y‖ ≤ ‖a X‖+1 := by
      have hh := (ha.norm.tendsto X).eventually (eventually_lt_nhds (lt_add_one ‖a X‖))
      exact hh.mono (fun Y hY => hY.le)
    have hv : ∀ᶠ Y in 𝓝 X, LipschitzOnWith ⟨1+(‖a X‖+1),by positivity⟩ (v Y) univ := by
      filter_upwards [hb] with Y hY
      exact (complex_horizon_linear_lipschitz (by positivity) hY).lipschitzOnWith
    have he := ODE_solution_unique_of_eventually hv
      (Eventually.of_forall (fun Y => ⟨hF Y,mem_univ _⟩))
      (Eventually.of_forall (fun Y => ⟨hG Y,mem_univ _⟩)) hX
    exact he
  have hSuniv : S = univ := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨X0,Prod.ext h0 h1⟩
  funext X
  have he : X ∈ S := by rw [hSuniv]; trivial
  exact congrArg Prod.fst he

theorem complex_horizon_exp_atBot {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun X : ℝ => Complex.exp (z*(X:ℂ))) atBot (𝓝 0) := by
  have hx : Tendsto (fun X : ℝ => z.re*X) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos hz).mpr tendsto_id
  have he := Real.tendsto_exp_atBot.comp hx
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Function.comp_def] using he

theorem complex_horizon_normalized_decay {z C : ℂ} {f : ℝ → ℂ}
    (hz : 0 < z.re) (hC : C ≠ 0)
    (hf : Tendsto (fun X => f X/(C*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    Tendsto f atBot (𝓝 0) := by
  have he := (complex_horizon_exp_atBot hz).const_mul C
  have ht := hf.mul he
  simp only [mul_zero,one_mul] at ht
  exact ht.congr' (Eventually.of_forall (fun X => div_mul_cancel₀ (f X)
    (mul_ne_zero hC (Complex.exp_ne_zero _))))

/-- True full-state horizon boundary uniqueness. Zero Wronskian determines
one initial state near the horizon; local ODE uniqueness propagates globally.
In particular a global zero-free complex Jost function is NOT a premise. -/
theorem complex_horizon_in_ode_unique {z : ℂ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hs : potentialMass V < ‖z‖) (hVc : Continuous V)
    (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) ((z^2+(V X:ℂ))*f X) X)
    (hfunit : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    f = complexHorizonIN V z := by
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
  have hWd (X : ℝ) : HasDerivAt W 0 X := by
    have hd := ((hfdd X).mul (hHd X)).sub ((hfd X).mul (hHdd X))
    convert hd using 1
    dsimp [H]
    ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hfpzero.mul hHzero).sub (hfzero.mul hHpzero)
  have hWzero (X : ℝ) : W X = 0 := by
    have hc (Y : ℝ) : W Y = W X := is_const_of_deriv_eq_zero
      (fun Y => (hWd Y).differentiableAt) (fun Y => (hWd Y).deriv) Y X
    have hl : Tendsto W atBot (𝓝 (W X)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
    exact tendsto_nhds_unique hl hWlim
  obtain ⟨X0,hX0⟩ := ((complex_horizon_envelope_atBot hz.le hz0 hV hs).eventually_ne one_ne_zero).exists
  have hHne : H X0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hX0
  let c := f X0/H X0
  have hc0 : f X0 = c*H X0 := by dsimp [c]; field_simp
  have hc1 : deriv f X0 = c*deriv H X0 := by
    dsimp [c]
    field_simp
    exact sub_eq_zero.mp (hWzero X0)
  let g : ℝ → ℂ := fun X => c*H X
  have hgd' (X : ℝ) : HasDerivAt g (c*deriv H X) X := (hHd X).const_mul c
  have hgd (X : ℝ) : HasDerivAt g (deriv g X) X := by rw [(hgd' X).deriv]; exact hgd' X
  have hgdd (X : ℝ) : HasDerivAt (deriv g) ((z^2+(V X:ℂ))*g X) X := by
    have he : deriv g = fun Y => c*deriv H Y := funext (fun Y => (hgd' Y).deriv)
    rw [he]
    convert (hHdd X).const_mul c using 1
    dsimp [g]
    ring
  have hfg : f = g := complex_scalar_ode_initial_unique (by fun_prop) hfd hfdd hgd hgdd X0 hc0
    (by rw [(hgd' X0).deriv]; exact hc1)
  have hqlim : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 c) := by
    have ht := hHunit.const_mul c
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [] with X
    rw [hfg]
    dsimp [g,H,complexHorizonIN]
    field_simp
    <;> ring
  have hc : c = 1 := tendsto_nhds_unique hqlim hfunit
  funext X
  rw [hfg]
  change c*H X = complexHorizonIN V z X
  rw [hc,one_mul]

theorem physical_complex_horizon_unique (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (z : ℂ) (hz : 0 < z.re) (hs : potentialMass (physicalPotential p ell) < ‖z‖)
    {f : ℝ → ℂ} (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) ((z^2+(physicalPotential p ell X:ℂ))*f X) X)
    (hfunit : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    f = complexHorizonIN (physicalPotential p ell) z := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact complex_horizon_in_ode_unique hz hi hs hc hfd hfdd hfunit hfpunit
end RWZ
