import RWZ.SpecialFrequencyCHField

namespace RWZ
open Filter
open scoped Topology
set_option maxHeartbeats 1200000

noncomputable def chFiniteField (L : ℝ) (N : ℕ) (X : ℝ) : ℂ :=
  physicalRWLowerASGerm L N X (-(N:ℂ)/2)

/-- Actual finite RW CH selection in the manuscript's W=uv'-vu'
normalization. It consumes the finite-prefix selector and proved basis. -/
theorem ch_actual_selection {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    chFiniteField L N X = chPhi L X*(1+chSelected L N*(chIntegral L X:ℂ)) := by
  rw [chFiniteField,ch_actual_field_combination hL N hN hfreq X,chCombination,ch_positive_reduction hL X]
  have hn : (N:ℂ) = 2*(darbouxGamma L:ℂ) := by exact_mod_cast hfreq
  rw [chSelected,hn,chPsi]
  ring

theorem ch_actual_selector_formula {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    chSelected L N = (N:ℂ)*((L+1:ℝ):ℂ)^2*(-1)^N*
      ((∑ j ∈ Finset.Ico 1 N, physicalRWCoeff L (N-j)*
        selectionPrefixDerivative (physicalRWCoeff L) N j)/(2*(N:ℂ))-
        physicalTaylorCoeff (miracleSeed L) N) := by
  rw [chSelected,chDelta,selection_actual_rw_explicit_prefix hL N hN hfreq]

theorem ch_integer_ell_selection (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    chFiniteField (multipoleL ell) (removableASIndex ell) X =
      chPhi (multipoleL ell) X*(1+chSelected (multipoleL ell) (removableASIndex ell)*
        (chIntegral (multipoleL ell) X:ℂ)) :=
  ch_actual_selection (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X

theorem ch_integer_ell_selector_formula (ell : ℕ) (hell : 2 ≤ ell) :
    chSelected (multipoleL ell) (removableASIndex ell) =
      (removableASIndex ell:ℂ)*((multipoleL ell+1:ℝ):ℂ)^2*(-1)^(removableASIndex ell)*
        ((∑ j ∈ Finset.Ico 1 (removableASIndex ell), physicalRWCoeff (multipoleL ell) (removableASIndex ell-j)*
          selectionPrefixDerivative (physicalRWCoeff (multipoleL ell)) (removableASIndex ell) j)/
            (2*(removableASIndex ell:ℂ))-
          physicalTaylorCoeff (miracleSeed (multipoleL ell)) (removableASIndex ell)) :=
  ch_actual_selector_formula (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell)

theorem ch_actual_field_equation {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    HasDerivAt (deriv (chFiniteField L N))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*chFiniteField L N X) X := by
  have he : chFiniteField L N = chCombination L N :=
    funext (ch_actual_field_combination hL N hN hfreq)
  rw [he]
  exact ch_combination_equation hL N X

theorem ch_integral_leading {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => (chIntegral L X:ℂ)/Complex.exp ((2*(darbouxGamma L:ℂ))*(X:ℂ)))
      atBot (𝓝 (1/(2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2))) := by
  have hg : (darbouxGamma L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_gamma_positive hL).ne'
  have hp : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hk : 2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) (pow_ne_zero _ hp)
  have ht := (ch_positive_unit hL).1.div
    ((ch_phi_unit hL).1.const_mul (2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2)) (by simpa using hk)
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [] with X
  change (chPositive L X/Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ)))/
    (2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*
      (chPhi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))) = _
  rw [ch_positive_reduction hL X,chPsi,
    show -(darbouxGamma L:ℂ)*(X:ℂ) = -((darbouxGamma L:ℂ)*(X:ℂ)) by ring,Complex.exp_neg,
    show (2*(darbouxGamma L:ℂ))*(X:ℂ) = (darbouxGamma L:ℂ)*(X:ℂ)+(darbouxGamma L:ℂ)*(X:ℂ) by ring,
    Complex.exp_add]
  push_cast at hp hk ⊢
  field_simp [hg,hp,hk,ch_phi_nonzero hL X,Complex.exp_ne_zero]
  <;> ring

theorem ch_integral_zero {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => (chIntegral L X:ℂ)) atBot (𝓝 0) := by
  have hs : 0 < (2*(darbouxGamma L:ℂ)).re := by simpa using mul_pos (by norm_num : (0:ℝ)<2) (special_gamma_positive hL)
  have ht := (ch_integral_leading hL).mul (complex_horizon_exp_atBot hs)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [] with X
  exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)

theorem ch_recessive_growing_ratios {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => chPositive L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 0) ∧
    Tendsto (fun X => deriv (chPositive L) X/
      (-(darbouxGamma L:ℂ)*Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))) atBot (𝓝 0) := by
  have hs : 0 < (darbouxGamma L:ℂ).re := by simpa using special_gamma_positive hL
  have hg : (darbouxGamma L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_gamma_positive hL).ne'
  have h0 := complex_horizon_normalized_decay hs one_ne_zero (by simpa using (ch_positive_unit hL).1)
  have h1 := complex_horizon_normalized_decay hs hg (ch_positive_unit hL).2
  have he := complex_horizon_exp_atBot hs
  constructor
  · have ht := h0.mul he
    simpa only [zero_mul,neg_mul,Complex.exp_neg,div_inv_eq_mul] using ht
  · have ht := ((h1.mul he).div_const (-(darbouxGamma L:ℂ)))
    simp only [zero_mul,zero_div] at ht
    apply ht.congr'
    filter_upwards [] with X
    simp only [neg_mul,Complex.exp_neg]
    field_simp [hg,Complex.exp_ne_zero]
    <;> ring

theorem ch_actual_unit_growing_state {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    Tendsto (fun X => chFiniteField L N X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (chFiniteField L N) X/
      (-(darbouxGamma L:ℂ)*Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))) atBot (𝓝 1) := by
  have he : chFiniteField L N = chCombination L N := funext (ch_actual_field_combination hL N hN hfreq)
  rw [he]
  constructor
  · have ht := (ch_phi_unit hL).1.add ((ch_recessive_growing_ratios hL).1.const_mul ((-1:ℂ)^N*chDelta L N))
    simp only [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [] with X
    simp only [chCombination,add_div,mul_div_assoc]
  · have ht := (ch_phi_unit hL).2.add ((ch_recessive_growing_ratios hL).2.const_mul ((-1:ℂ)^N*chDelta L N))
    simp only [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [] with X
    rw [(ch_combination_derivative hL N X).deriv,add_div,mul_div_assoc]

end RWZ
