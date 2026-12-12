import RWZ.DarbouxCompactSourcePhysical
import RWZ.AlgebraicallySpecialSeed

/-! POSITIVE gamma actual UP selection. The raw Xi has infinity coefficient
L-2, hence the unit actual UP is Xi/(L-2). No lower-AS selection is asserted. -/
namespace RWZ.DarbouxCompactAllUpper
open Filter GreenKernel PhysicalCompactInverse
open scoped Topology

theorem gamma_positive {L : ℝ} (hL : 6≤L) : 0<darbouxGamma L := by
  unfold darbouxGamma
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

noncomputable def normalizedXi (L X : ℝ) : ℂ := (specialXi L X:ℂ)/((L:ℂ)-2)

theorem xi_complex_derivative {L : ℝ} (hL : 6≤L) (X : ℝ) :
    HasDerivAt (fun x => (specialXi L x:ℂ))
      (-physicalDarbouxU L X*(specialXi L X:ℂ)) X := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_mul,physicalDarbouxU] using
    (special_xi_derivative hL X).ofReal_comp

theorem normalized_derivative {L : ℝ} (hL : 6≤L) (X : ℝ) :
    HasDerivAt (normalizedXi L) (-physicalDarbouxU L X*normalizedXi L X) X := by
  convert (xi_complex_derivative hL X).div_const ((L:ℂ)-2) using 1
  dsimp [normalizedXi]; ring

theorem normalized_equation {L : ℝ} (hL : 6≤L) (X : ℝ) :
    HasDerivAt (deriv (normalizedXi L))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*normalizedXi L X) X := by
  have he : deriv (normalizedXi L)=fun x => -physicalDarbouxU L x*normalizedXi L x :=
    funext (fun x => (normalized_derivative hL x).deriv)
  rw [he]
  have hU := (physical_darboux_complex_derivative hL X).differentiableAt.hasDerivAt
  convert hU.neg.mul (normalized_derivative hL X) using 1
  rw [(physical_darboux_complex_factorization hL X).1]
  ring

/-- Exact upper unit-row quotient; no asymptotic coefficient premise. -/
theorem normalized_value_ratio {L : ℝ} (hL : 6≤L) (X : ℝ) :
    normalizedXi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))=
      ((L:ℂ)-2+3*(exteriorZ X:ℂ))/((L:ℂ)-2) := by
  have hb : (L:ℂ)-2≠0 := by exact_mod_cast (show L-2≠0 by linarith)
  unfold normalizedXi specialXi
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  have he : ((-darbouxGamma L*X:ℝ):ℂ)=-(darbouxGamma L:ℂ)*(X:ℂ) := by push_cast; ring
  rw [he]
  push_cast
  field_simp [hb,Complex.exp_ne_zero]
  ring

/-- Actual value and physical derivative units at positive gamma. -/
theorem normalized_unit_state {L : ℝ} (hL : 6≤L) :
    Tendsto (fun X => normalizedXi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) atTop (𝓝 1) ∧
    Tendsto (fun X => deriv (normalizedXi L) X/
      (-(darbouxGamma L:ℂ)*Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))) atTop (𝓝 1) := by
  have hb : (L:ℂ)-2≠0 := by exact_mod_cast (show L-2≠0 by linarith)
  have hr : Tendsto (fun X => L-2+3*exteriorZ X) atTop (𝓝 (L-2)) := by
    convert (exterior_z_infinity_limit.const_mul 3).const_add (L-2) using 1
    ring
  have hc := (Complex.continuous_ofReal.tendsto (L-2)).comp hr
  have hv : Tendsto (fun X => normalizedXi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))
      atTop (𝓝 1) := by
    have ht := hc.div_const ((L:ℂ)-2)
    push_cast at ht
    have he : (fun X => normalizedXi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) =
        (fun X => ((L:ℂ)-2+3*(exteriorZ X:ℂ))/((L:ℂ)-2)) :=
      funext (normalized_value_ratio hL)
    rw [he]
    simpa [Function.comp_def,div_self hb] using ht
  refine ⟨hv,?_⟩
  have hg : (darbouxGamma L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (gamma_positive hL).ne'
  have ht := (((physical_darboux_complex_endpoint_limits hL).2.div_const
    (darbouxGamma L:ℂ)).mul hv)
  simp only [div_self hg,one_mul] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(normalized_derivative hL X).deriv]
  field_simp [hg,Complex.exp_ne_zero]

/-- The ALREADY CONSTRUCTED actual UP at s=+gamma, with explicit coefficient.
Selection uses legitimate positive-Re right-boundary uniqueness, never a
lower-frequency growing-wave argument. -/
theorem physical_UP_at_gamma (ell : ℕ) (hell : 2≤ell) :
    (physicalUP .axial ell hell (darbouxGamma (multipoleL ell):ℂ)
      (by simpa using gamma_positive (multipole_L_bound ell hell))).value=
      normalizedXi (multipoleL ell) := by
  let L := multipoleL ell
  let s : ℂ := darbouxGamma L
  have hs : 0<s.re := by simpa [s] using gamma_positive (multipole_L_bound ell hell)
  have hA : Continuous (fun X => s^2+(physicalRW L X:ℂ)) := by
    have := physical_rw_continuous L
    fun_prop
  let F : ClassicalSolution (fun X => s^2+(physicalRW L X:ℂ)) :=
    classicalOfState hA (normalizedXi L)
      (fun X => (normalized_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt)
      (normalized_equation (multipole_L_bound ell hell))
  have hu := upper_kernel_up_unit hs (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1
  exact right_classical_unit_unique (physical_rw_continuous L) s hs
    (physicalUP .axial ell hell s hs) F hu.1 hu.2
    (normalized_unit_state (multipole_L_bound ell hell)).1
    (normalized_unit_state (multipole_L_bound ell hell)).2

/-- Both actual spatial rows, rather than a leading boundary value. -/
theorem physical_UP_gamma_rows (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    let U := physicalUP .axial ell hell (darbouxGamma (multipoleL ell):ℂ)
      (by simpa using gamma_positive (multipole_L_bound ell hell))
    U.value X=normalizedXi (multipoleL ell) X ∧
      deriv U.value X=-physicalDarbouxU (multipoleL ell) X*normalizedXi (multipoleL ell) X := by
  have he := physical_UP_at_gamma ell hell
  constructor
  · exact congrFun he X
  · have hd := congrArg (fun f : ℝ → ℂ => deriv f X) he
    simpa only [(normalized_derivative (multipole_L_bound ell hell) X).deriv] using hd

theorem physical_UP_gamma_annihilated (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    darbouxWave (physicalDarbouxU (multipoleL ell))
      (physicalUP .axial ell hell (darbouxGamma (multipoleL ell):ℂ)
        (by simpa using gamma_positive (multipole_L_bound ell hell))).value X=0 := by
  have h := physical_UP_gamma_rows ell hell X
  dsimp [darbouxWave]
  rw [h.1,h.2]
  ring

end RWZ.DarbouxCompactAllUpper
