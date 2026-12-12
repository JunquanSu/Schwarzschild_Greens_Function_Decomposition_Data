import RWZ.SpecialFrequencyLaurent
import RWZ.PhysicalFrobeniusPropagation

/-! F7 only: identify the exact inverse-seed solution at the exceptional
positive frequency with the ALREADY CONSTRUCTED physical polar IN family.
This is not a new canonical-family or horizon-mode construction. The source
equation and both endpoint-state limits are proved, not caller assumptions.
Lower physical infinity-bank selection remains a distinct global obligation. -/
namespace RWZ
open Filter
open scoped Topology

noncomputable def specialInverseXi (L X : ℝ) : ℂ :=
  ((L+1:ℝ):ℂ)/(specialXi L X:ℂ)

theorem special_inverse_xi_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (specialInverseXi L)
      (physicalDarbouxU L X*specialInverseXi L X) X := by
  have hx : (specialXi L X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (special_xi_positive hL X))
  have h := (hasDerivAt_const X ((L+1:ℝ):ℂ)).div
    ((special_xi_derivative hL X).ofReal_comp) hx
  convert h using 1
  dsimp [specialInverseXi,physicalDarbouxU]
  push_cast
  field_simp [hx]
  <;> ring

theorem special_inverse_xi_equation {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (deriv (specialInverseXi L))
      (((darbouxGamma L:ℂ)^2+(physicalZerilli ((L-2)/2) X:ℂ))*
        specialInverseXi L X) X := by
  have he : deriv (specialInverseXi L) =
      (fun x => physicalDarbouxU L x*specialInverseXi L x) :=
    funext (fun x => (special_inverse_xi_derivative hL x).deriv)
  rw [he]
  have h := (physical_darboux_complex_derivative hL X).mul
    (special_inverse_xi_derivative hL X)
  convert h using 1
  have hf := (physical_darboux_complex_factorization hL X).2
  rw [(physical_darboux_complex_derivative hL X).deriv] at hf
  rw [hf]
  ring

theorem special_inverse_xi_normalized {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    specialInverseXi L X/Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ)) =
      ((L+1:ℝ):ℂ)/((L-2+3*exteriorZ X:ℝ):ℂ) := by
  have hd : ((L-2+3*exteriorZ X:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt
      (darboux_denominator_positive hL (exterior_z_mem X).1))
  unfold specialInverseXi specialXi
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  rw [show ((-darbouxGamma L*X:ℝ):ℂ) = -((darbouxGamma L:ℂ)*(X:ℂ)) by push_cast; ring,
    Complex.exp_neg]
  push_cast at hd
  field_simp [hd,Complex.exp_ne_zero]
  <;> ring

theorem special_inverse_xi_unit_state {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => specialInverseXi L X/Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (specialInverseXi L) X/
      ((darbouxGamma L:ℂ)*Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ)))) atBot (𝓝 1) := by
  have hL1 : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h; linarith)
  have hreal : Tendsto (fun X => L-2+3*exteriorZ X) atBot (𝓝 (L+1)) := by
    convert (exterior_z_horizon_limit.const_mul 3).const_add (L-2) using 1 <;> ring
  have hc := (Complex.continuous_ofReal.tendsto (L+1)).comp hreal
  have hu : Tendsto (fun X => specialInverseXi L X/
      Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 1) := by
    have ht : Tendsto (fun X : ℝ => ((L+1:ℝ):ℂ)/((L-2+3*exteriorZ X:ℝ):ℂ))
        atBot (𝓝 (((L+1:ℝ):ℂ)/((L+1:ℝ):ℂ))) := tendsto_const_nhds.div hc hL1
    simpa only [←special_inverse_xi_normalized hL,div_self hL1] using ht
  refine ⟨hu,?_⟩
  have hg : (darbouxGamma L:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (special_gamma_positive hL))
  have ht := ((physical_darboux_complex_endpoint_limits hL).1.div_const
    (darbouxGamma L:ℂ)).mul hu
  simp only [div_self hg,one_mul] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(special_inverse_xi_derivative hL X).deriv]
  field_simp [hg,Complex.exp_ne_zero]
  <;> ring

/-- Actual physical selection at the special positive frequency. The
existing canonical uniqueness theorem is consumed, never reconstructed. -/
theorem special_inverse_xi_canonical {L : ℝ} (hL : 6 ≤ L) :
    specialInverseXi L = physicalZerilliCanonicalHorizon ((L-2)/2) (by linarith)
      (darbouxGamma L:ℂ) := by
  have hs : 0 < (darbouxGamma L:ℂ).re := by
    simpa using special_gamma_positive hL
  exact canonical_horizon_unique (physicalZerilliExpansion ((L-2)/2) (by linarith))
    (darbouxGamma L:ℂ) hs
    (fun X => (special_inverse_xi_derivative hL X).differentiableAt.hasDerivAt)
    (special_inverse_xi_equation hL)
    (special_inverse_xi_unit_state hL).1 (special_inverse_xi_unit_state hL).2

theorem special_inverse_xi_nonzero {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    specialInverseXi L X ≠ 0 := by
  apply div_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (by intro h; linarith)
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (special_xi_positive hL X))

/-- Actual lower AS horizon Laurent coefficient, consuming the existing
global meromorphic family. No radial matching or residue premise occurs.
The finite obstruction is still an actual source-defined quantity, not an
assumed explicit constant or a proof of a complete Green-kernel pole. -/
theorem special_polar_laurent {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℂ)/2 = (darbouxGamma L:ℂ)) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(darbouxGamma L:ℂ))*
      physicalZerilliCanonicalHorizon ((L-2)/2) (by linarith) s X)
      (𝓝[≠] (-(darbouxGamma L:ℂ)))
      (𝓝 (physicalSourceResidue (physicalZerilliCoeff ((L-2)/2)) N*specialInverseXi L X)) := by
  have h := physical_zerilli_global_horizon_residue ((L-2)/2) (by linarith) N hN X
  simp only [neg_div,hfreq] at h
  rw [←congrFun (special_inverse_xi_canonical hL) X] at h
  exact h

/-- Unconditional ell=2 instance; the arithmetic lambda expression is kept
literal so the dependent family argument is unchanged by simplification. -/
theorem special_ell_two_polar_laurent (X : ℝ) :
    Tendsto (fun s : ℂ => (s+4)*
      physicalZerilliCanonicalHorizon ((6-2)/2) (by norm_num) s X)
      (𝓝[≠] (-4:ℂ))
      (𝓝 (physicalSourceResidue (physicalZerilliCoeff ((6-2)/2)) 8*specialInverseXi 6 X)) := by
  have h := special_polar_laurent (by norm_num : (6:ℝ) ≤ 6) 8 (by norm_num)
    (by norm_num [darbouxGamma]) X
  have hg : (darbouxGamma 6:ℂ) = 4 := by norm_num [darbouxGamma]
  simpa only [hg] using h

end RWZ
