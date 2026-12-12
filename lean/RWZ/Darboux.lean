import RWZ.PhysicalZerilli
import RWZ.Algebra
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual RW/Zerilli factorization in z=1/rho and the normalized state
Wronskian identity. Exceptional gamma ± i k frequencies are excluded
explicitly, not assigned a value by field division. -/
namespace RWZ
open Filter
open scoped Topology

noncomputable def darbouxGamma (L : ℝ) : ℝ := L*(L-2)/6

noncomputable def darbouxU (L z : ℝ) : ℝ :=
  darbouxGamma L+3*z^2*(1-z)/(L-2+3*z)

noncomputable def darbouxUz (L z : ℝ) : ℝ :=
  3*((2*z-3*z^2)*(L-2+3*z)-3*z^2*(1-z))/(L-2+3*z)^2

noncomputable def darbouxUX (L z : ℝ) : ℝ :=
  -(z^2*(1-z))*darbouxUz L z

theorem darboux_denominator_positive {L z : ℝ} (hL : 6 ≤ L) (hz : 0 < z) :
    0 < L-2+3*z := by linarith

theorem darboux_rw_factorization (L z : ℝ) (hd : L-2+3*z ≠ 0) :
    rwPotential L z = darbouxU L z^2-darbouxUX L z-darbouxGamma L^2 := by
  unfold rwPotential darbouxU darbouxUX darbouxUz darbouxGamma
  field_simp [hd]
  <;> ring

theorem darboux_z_factorization (L z : ℝ) (hd : L-2+3*z ≠ 0) :
    zerilliPotential ((L-2)/2) z =
      darbouxU L z^2+darbouxUX L z-darbouxGamma L^2 := by
  unfold zerilliPotential darbouxU darbouxUX darbouxUz darbouxGamma
  have hd' : 2*((L-2)/2)+3*z ≠ 0 := by convert hd using 1 <;> ring
  field_simp [hd,hd']
  <;> ring

theorem darboux_u_derivative (L z : ℝ) (hd : L-2+3*z ≠ 0) :
    HasDerivAt (darbouxU L) (darbouxUz L z) z := by
  have hn := (((hasDerivAt_id z).pow 2).mul_const 3).mul
    ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
  have hdv := ((hasDerivAt_id z).const_mul 3).const_add (L-2)
  have h := (hn.div hdv hd).const_add (darbouxGamma L)
  have hefun : darbouxU L =
      (fun x => darbouxGamma L+x^2*3*(1-x)/(L-2+3*x)) := by
    funext x
    unfold darbouxU
    ring
  rw [hefun]
  convert h using 1 <;> simp only [darbouxUz, id_eq, Nat.cast_ofNat]
  <;> ring

theorem physical_darboux_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (fun X => darbouxU L (exteriorZ X))
      (darbouxUX L (exteriorZ X)) X := by
  have hd : L-2+3*exteriorZ X ≠ 0 :=
    ne_of_gt (darboux_denominator_positive hL (exterior_z_mem X).1)
  convert (darboux_u_derivative L (exteriorZ X) hd).comp X
    (exterior_z_derivative X) using 1 <;> unfold darbouxUX <;> ring

/-- Actual physical potentials and tortoise derivative, with no derivative
or factorization premise supplied by a caller. -/
theorem physical_darboux_factorization {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    physicalRW L X = darbouxU L (exteriorZ X)^2-
      deriv (fun X => darbouxU L (exteriorZ X)) X-darbouxGamma L^2 ∧
    physicalZerilli ((L-2)/2) X = darbouxU L (exteriorZ X)^2+
      deriv (fun X => darbouxU L (exteriorZ X)) X-darbouxGamma L^2 := by
  have hd : L-2+3*exteriorZ X ≠ 0 :=
    ne_of_gt (darboux_denominator_positive hL (exterior_z_mem X).1)
  rw [(physical_darboux_derivative hL X).deriv]
  exact ⟨darboux_rw_factorization L (exteriorZ X) hd,
    darboux_z_factorization L (exteriorZ X) hd⟩

/-- The two transformed rows use the RW radial equation and the factorization.
This identity makes the otherwise easy-to-miss frequency factor explicit. -/
theorem darboux_state_wronskian (U γ k f df g dg : ℂ) :
    wronskian (df+U*f) ((U^2-γ^2-k^2)*f+U*df)
      (dg+U*g) ((U^2-γ^2-k^2)*g+U*dg) =
      (γ^2+k^2)*wronskian f df g dg := by
  unfold wronskian
  ring

theorem darboux_normalized_wronskian (U γ k f df g dg : ℂ)
    (hm : γ-Complex.I*k ≠ 0) (hp : γ+Complex.I*k ≠ 0) :
    wronskian ((df+U*f)/(γ-Complex.I*k))
      (((U^2-γ^2-k^2)*f+U*df)/(γ-Complex.I*k))
      ((dg+U*g)/(γ+Complex.I*k))
      (((U^2-γ^2-k^2)*g+U*dg)/(γ+Complex.I*k)) =
      wronskian f df g dg := by
  have he : (γ-Complex.I*k)*(γ+Complex.I*k) = γ^2+k^2 := by
    ring_nf
    simp
  calc
    _ = wronskian (df+U*f) ((U^2-γ^2-k^2)*f+U*df)
        (dg+U*g) ((U^2-γ^2-k^2)*g+U*dg)/
          ((γ-Complex.I*k)*(γ+Complex.I*k)) := by
      unfold wronskian
      field_simp [hm,hp]
      <;> ring
    _ = ((γ^2+k^2)*wronskian f df g dg)/
          ((γ-Complex.I*k)*(γ+Complex.I*k)) := by
      rw [darboux_state_wronskian]
    _ = wronskian f df g dg := by
      rw [←he]
      exact mul_div_cancel_left₀ _ (mul_ne_zero hm hp)

/-- Boundary rescaling alone never changes an ordinary Green kernel when
the Wronskian and numerator use the same pair. Mixing conventions does. -/
theorem green_kernel_rescaling (a b f df g dg : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hW : wronskian f df g dg ≠ 0) :
    (a*f)*(b*g)/wronskian (a*f) (a*df) (b*g) (b*dg) =
      f*g/wronskian f df g dg := by
  have he : wronskian (a*f) (a*df) (b*g) (b*dg) =
      a*b*wronskian f df g dg := by unfold wronskian; ring
  rw [he]
  field_simp [ha,hb,hW]
  <;> ring

/-- At a zero normalization factor the generic quotient is not the physical
limit. Lean's totalized division makes this a useful exact negative control. -/
theorem darboux_exceptional_nonextension :
    wronskian ((0+(0:ℂ)*1)/(1-Complex.I*(-Complex.I)))
      (((0^2-1^2-(-Complex.I)^2)*1+0*0)/(1-Complex.I*(-Complex.I)))
      ((1+0*0)/(1+Complex.I*(-Complex.I)))
      (((0^2-1^2-(-Complex.I)^2)*0+0*1)/(1+Complex.I*(-Complex.I))) ≠
      wronskian 1 0 0 1 := by
  norm_num [wronskian, Complex.I_sq]

noncomputable def darbouxWave (U f : ℝ → ℂ) (X : ℝ) : ℂ :=
  deriv f X+U X*f X

/-- The first transformed state is derived from the actual differential
equation. No differentiability of an asymptotic remainder is used. -/
theorem darboux_wave_derivative (U f : ℝ → ℂ) (γ k : ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((U X^2-deriv U X-γ^2-k^2)*f X) X) (X : ℝ) :
    HasDerivAt (darbouxWave U f)
      ((U X^2-γ^2-k^2)*f X+U X*deriv f X) X := by
  have h := (hfdd X).add ((hU X).mul (hf X))
  convert h using 1 <;> dsimp [darbouxWave] <;> ring

/-- A classical solution of the axial factored equation transforms to a
classical solution of its polar partner. The second derivative is proved
from the equation, not posited as a new hypothesis about the transform. -/
theorem darboux_wave_equation (U f : ℝ → ℂ) (γ k : ℂ)
    (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((U X^2-deriv U X-γ^2-k^2)*f X) X) (X : ℝ) :
    HasDerivAt (deriv (darbouxWave U f))
      ((U X^2+deriv U X-γ^2-k^2)*darbouxWave U f X) X := by
  have he : deriv (darbouxWave U f) =
      (fun X => (U X^2-γ^2-k^2)*f X+U X*deriv f X) := by
    funext x
    exact (darboux_wave_derivative U f γ k hU hf hfdd x).deriv
  rw [he]
  have hscalar : HasDerivAt (fun x => U x^2-γ^2-k^2)
      (deriv U X*U X+U X*deriv U X) X := by
    have hsqfun : (fun x => U x^2-γ^2-k^2) =
        (fun x => U x*U x-γ^2-k^2) := by funext x; ring
    rw [hsqfun]
    exact (((hU X).mul (hU X)).sub_const (γ^2)).sub_const (k^2)
  have h := hscalar.mul (hf X)
  have h' := h.add ((hU X).mul (hfdd X))
  convert h' using 1 <;> dsimp [darbouxWave] <;> ring

noncomputable def physicalDarbouxU (L X : ℝ) : ℂ :=
  (darbouxU L (exteriorZ X) : ℂ)

theorem physical_darboux_complex_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (physicalDarbouxU L) (darbouxUX L (exteriorZ X) : ℂ) X := by
  simpa [physicalDarbouxU] using (physical_darboux_derivative hL X).ofReal_comp

theorem physical_darboux_complex_factorization {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    (physicalRW L X : ℂ) = physicalDarbouxU L X^2-
      deriv (physicalDarbouxU L) X-(darbouxGamma L : ℂ)^2 ∧
    (physicalZerilli ((L-2)/2) X : ℂ) = physicalDarbouxU L X^2+
      deriv (physicalDarbouxU L) X-(darbouxGamma L : ℂ)^2 := by
  have h := physical_darboux_factorization hL X
  rw [(physical_darboux_derivative hL X).deriv] at h
  rw [(physical_darboux_complex_derivative hL X).deriv]
  unfold physicalDarbouxU
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- A physical complex-frequency RW solution, for the actual Schwarzschild
potential and real tortoise inverse, maps to the actual Zerilli equation. -/
theorem physical_darboux_wave_equation {L : ℝ} (hL : 6 ≤ L) (k : ℂ)
    (f : ℝ → ℂ) (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f) (((physicalRW L X : ℂ)-k^2)*f X) X)
    (X : ℝ) :
    HasDerivAt (deriv (darbouxWave (physicalDarbouxU L) f))
      (((physicalZerilli ((L-2)/2) X : ℂ)-k^2)*
        darbouxWave (physicalDarbouxU L) f X) X := by
  have hU : ∀ x, HasDerivAt (physicalDarbouxU L)
      (deriv (physicalDarbouxU L) x) x := by
    intro x
    exact (physical_darboux_complex_derivative hL x).differentiableAt.hasDerivAt
  have hq : ∀ x, HasDerivAt (deriv f)
      ((physicalDarbouxU L x^2-deriv (physicalDarbouxU L) x-
        (darbouxGamma L : ℂ)^2-k^2)*f x) x := by
    intro x
    rw [←(physical_darboux_complex_factorization hL x).1]
    exact hfdd x
  have h := darboux_wave_equation (physicalDarbouxU L) f (darbouxGamma L) k hU hf hq X
  rwa [←(physical_darboux_complex_factorization hL X).2] at h

theorem exterior_rho_horizon_limit : Tendsto exteriorRho atBot (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun X => ha.trans (exterior_rho_gt_one X))
  · intro b hb
    filter_upwards [eventually_lt_atBot (tortoise b)] with X hX
    by_contra! hρ
    have h := tortoise_strictMono.monotoneOn hb (exterior_rho_gt_one X) hρ
    rw [exterior_inverse] at h
    linarith

theorem exterior_rho_infinity_limit : Tendsto exteriorRho atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (tortoise (max b 2))] with X hX
  by_contra! hρ
  have hc : 1 < max b 2 := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right b 2)
  have h := tortoise_strictMono (exterior_rho_gt_one X) hc
    (lt_of_lt_of_le hρ (le_max_left b 2))
  rw [exterior_inverse] at h
  linarith

theorem exterior_z_horizon_limit : Tendsto exteriorZ atBot (𝓝 1) := by
  simpa [exteriorZ] using exterior_rho_horizon_limit.inv₀ (by norm_num : (1:ℝ) ≠ 0)

theorem exterior_z_infinity_limit : Tendsto exteriorZ atTop (𝓝 0) := by
  simpa [exteriorZ] using tendsto_inv_atTop_zero.comp exterior_rho_infinity_limit

/-- The actual superpotential tends to the same gamma at both physical
endpoints; endpoint normalization is therefore not an assumed constant. -/
theorem physical_darboux_endpoint_limits {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => darbouxU L (exteriorZ X)) atBot (𝓝 (darbouxGamma L)) ∧
    Tendsto (fun X => darbouxU L (exteriorZ X)) atTop (𝓝 (darbouxGamma L)) := by
  have h0 := (darboux_u_derivative L 0 (by linarith)).continuousAt.tendsto
  have h1 := (darboux_u_derivative L 1 (by linarith)).continuousAt.tendsto
  constructor
  · simpa [Function.comp_def,darbouxU] using h1.comp exterior_z_horizon_limit
  · simpa [Function.comp_def,darbouxU] using h0.comp exterior_z_infinity_limit

/-- Unit endpoint amplitude is preserved by the denominator gamma+c.
The premises define the incident/outgoing boundary state; they do not
assume the desired transformed amplitude or any asymptotic error bound. -/
theorem darboux_unit_endpoint {l : Filter ℝ} (U f : ℝ → ℂ) (γ c : ℂ)
    (hn : γ+c ≠ 0) (hU : Tendsto U l (𝓝 γ))
    (hf : Tendsto (fun X => f X/Complex.exp (c*(X:ℂ))) l (𝓝 1))
    (hdf : Tendsto (fun X => deriv f X/Complex.exp (c*(X:ℂ))) l (𝓝 c)) :
    Tendsto (fun X => (darbouxWave U f X/(γ+c))/Complex.exp (c*(X:ℂ)))
      l (𝓝 1) := by
  have he : (fun X => (darbouxWave U f X/(γ+c))/Complex.exp (c*(X:ℂ))) =
      (fun X => (deriv f X/Complex.exp (c*(X:ℂ))+
        U X*(f X/Complex.exp (c*(X:ℂ))))/(γ+c)) := by
    funext X
    simp only [darbouxWave,div_eq_mul_inv]
    ring
  rw [he]
  have h := (hdf.add (hU.mul hf)).div_const (γ+c)
  simpa [mul_one,add_comm c γ,div_self hn] using h

theorem physical_darboux_complex_endpoint_limits {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (physicalDarbouxU L) atBot (𝓝 (darbouxGamma L : ℂ)) ∧
    Tendsto (physicalDarbouxU L) atTop (𝓝 (darbouxGamma L : ℂ)) := by
  have h := physical_darboux_endpoint_limits hL
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp h.1
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp h.2

/-- The actual horizon Darboux wave has the unit e^(-ikX) normalization,
except at its explicitly excluded algebraically special denominator. -/
theorem physical_darboux_unit_horizon {L : ℝ} (hL : 6 ≤ L) (k : ℂ)
    (f : ℝ → ℂ) (hn : (darbouxGamma L:ℂ)-Complex.I*k ≠ 0)
    (hf : Tendsto (fun X => f X/Complex.exp ((-Complex.I*k)*(X:ℂ))) atBot (𝓝 1))
    (hdf : Tendsto (fun X => deriv f X/Complex.exp ((-Complex.I*k)*(X:ℂ)))
      atBot (𝓝 (-Complex.I*k))) :
    Tendsto (fun X => (darbouxWave (physicalDarbouxU L) f X/
      ((darbouxGamma L:ℂ)-Complex.I*k))/Complex.exp ((-Complex.I*k)*(X:ℂ)))
      atBot (𝓝 1) := by
  simpa only [neg_mul, ←sub_eq_add_neg] using
    darboux_unit_endpoint (physicalDarbouxU L) f (darbouxGamma L) (-Complex.I*k)
      (by simpa [sub_eq_add_neg] using hn)
      (physical_darboux_complex_endpoint_limits hL).1 hf hdf

/-- The infinity wave uses the opposite frequency sign in the restoring
factor. No assumption about the transformed wave is used. -/
theorem physical_darboux_unit_infinity {L : ℝ} (hL : 6 ≤ L) (k : ℂ)
    (f : ℝ → ℂ) (hn : (darbouxGamma L:ℂ)+Complex.I*k ≠ 0)
    (hf : Tendsto (fun X => f X/Complex.exp ((Complex.I*k)*(X:ℂ))) atTop (𝓝 1))
    (hdf : Tendsto (fun X => deriv f X/Complex.exp ((Complex.I*k)*(X:ℂ)))
      atTop (𝓝 (Complex.I*k))) :
    Tendsto (fun X => (darbouxWave (physicalDarbouxU L) f X/
      ((darbouxGamma L:ℂ)+Complex.I*k))/Complex.exp ((Complex.I*k)*(X:ℂ)))
      atTop (𝓝 1) := by
  exact darboux_unit_endpoint (physicalDarbouxU L) f (darbouxGamma L) (Complex.I*k)
    hn (physical_darboux_complex_endpoint_limits hL).2 hf hdf

end RWZ
