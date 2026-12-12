import RWZ.AlgebraicallySpecialSeed
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! F7 consumer: exact exceptional-frequency denominator and Laurent jets.
No construction or identification of a physical continued numerator is
assumed silently. The jet lemmas below retain their explicit input hypotheses.
No core import or shared verification gate is changed by this module. -/
namespace RWZ
open Filter
open scoped Topology

noncomputable def specialFrequency (L : ℝ) : ℂ :=
  -Complex.I * (darbouxGamma L : ℂ)

theorem special_gamma_positive {L : ℝ} (hL : 6 ≤ L) : 0 < darbouxGamma L := by
  unfold darbouxGamma
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

theorem special_frequency_nonzero {L : ℝ} (hL : 6 ≤ L) : specialFrequency L ≠ 0 := by
  unfold specialFrequency
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (special_gamma_positive hL)))

theorem special_frequency_factor (L : ℝ) (k : ℂ) :
    (darbouxGamma L : ℂ)^2 + k^2 =
      (k-specialFrequency L)*(k+specialFrequency L) := by
  unfold specialFrequency
  ring_nf
  simp

/-- Residue from the numerator's continuity, not from an assumed pole. -/
theorem special_transfer_residue {L : ℝ} (hL : 6 ≤ L) (n : ℂ → ℂ)
    (hn : ContinuousAt n (specialFrequency L)) :
    Tendsto (fun k => (k-specialFrequency L)*
      (n k/((darbouxGamma L:ℂ)^2+k^2))) (𝓝[≠] specialFrequency L)
      (𝓝 (n (specialFrequency L)/(2*specialFrequency L))) := by
  have ha := special_frequency_nonzero hL
  have hid : Tendsto (fun k : ℂ => k) (𝓝[≠] specialFrequency L)
      (𝓝 (specialFrequency L)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : specialFrequency L+specialFrequency L ≠ 0 := by
    rw [←two_mul]; exact mul_ne_zero (by norm_num) ha
  have ht := (hn.tendsto.mono_left nhdsWithin_le_nhds).div
    (hid.add_const (specialFrequency L)) h2
  have ht' : Tendsto (fun k => n k/(k+specialFrequency L))
      (𝓝[≠] specialFrequency L) (𝓝 (n (specialFrequency L)/(2*specialFrequency L))) := by
    simpa only [two_mul] using ht
  have hp : ∀ᶠ k in 𝓝[≠] specialFrequency L, k+specialFrequency L ≠ 0 :=
    (hid.add_const (specialFrequency L)).eventually (eventually_ne_nhds h2)
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin,hp] with k hk hp
  have hd : k-specialFrequency L ≠ 0 := sub_ne_zero.mpr hk
  rw [special_frequency_factor]
  field_simp [hd,hp]
  <;> ring

/-- Finite part after subtracting the common rational pole. Both the
numerator derivative and denominator curvature contribute. -/
theorem special_transfer_finite_part {L : ℝ} (hL : 6 ≤ L)
    (n : ℂ → ℂ) (n' : ℂ) (hn : HasDerivAt n n' (specialFrequency L)) :
    Tendsto (fun k => n k/((darbouxGamma L:ℂ)^2+k^2)-
      (n (specialFrequency L)/(2*specialFrequency L))/(k-specialFrequency L))
      (𝓝[≠] specialFrequency L)
      (𝓝 (n'/(2*specialFrequency L)-
        n (specialFrequency L)/(4*(specialFrequency L)^2))) := by
  have ha := special_frequency_nonzero hL
  have hs : Tendsto (fun k => (n k-n (specialFrequency L))/(k-specialFrequency L))
      (𝓝[≠] specialFrequency L) (𝓝 n') := by
    simpa only [slope_fun_def_field] using
      hasDerivAt_iff_tendsto_slope.mp hn
  have hid : Tendsto (fun k : ℂ => k) (𝓝[≠] specialFrequency L)
      (𝓝 (specialFrequency L)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := hid.add_const (specialFrequency L)
  have h2 : specialFrequency L+specialFrequency L ≠ 0 := by
    rw [←two_mul]; exact mul_ne_zero (by norm_num) ha
  have hfirst : Tendsto (fun k => ((n k-n (specialFrequency L))/(k-specialFrequency L))/
      (k+specialFrequency L)) (𝓝[≠] specialFrequency L)
      (𝓝 (n'/(2*specialFrequency L))) := by
    simpa only [two_mul] using hs.div hd h2
  have hden : Tendsto (fun k : ℂ => (2*specialFrequency L)*(k+specialFrequency L))
      (𝓝[≠] specialFrequency L) (𝓝 (4*(specialFrequency L)^2)) := by
    convert tendsto_const_nhds.mul hd using 1 <;> ring
  have hlast : Tendsto (fun k : ℂ => n (specialFrequency L)/
      ((2*specialFrequency L)*(k+specialFrequency L)))
      (𝓝[≠] specialFrequency L) (𝓝 (n (specialFrequency L)/(4*(specialFrequency L)^2))) :=
    tendsto_const_nhds.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
  have ht' : Tendsto (fun k => ((n k-n (specialFrequency L))/(k-specialFrequency L))/
      (k+specialFrequency L)-n (specialFrequency L)/
        ((2*specialFrequency L)*(k+specialFrequency L)))
      (𝓝[≠] specialFrequency L)
      (𝓝 (n'/(2*specialFrequency L)-n (specialFrequency L)/(4*(specialFrequency L)^2))) := by
    exact hfirst.sub hlast
  have hp : ∀ᶠ k in 𝓝[≠] specialFrequency L, k+specialFrequency L ≠ 0 :=
    hd.eventually (eventually_ne_nhds h2)
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin,hp] with k hk hp
  have hka : k-specialFrequency L ≠ 0 := sub_ne_zero.mpr hk
  rw [special_frequency_factor]
  field_simp [hka,ha,hp]
  <;> ring

/-- Equal numerator values give the same pole; their different first jets
give the finite bank jump. Equal residues alone never identify the germs. -/
theorem special_transfer_bank_difference {L : ℝ} (hL : 6 ≤ L)
    (nR nL : ℂ → ℂ) (dR dL : ℂ)
    (hR : HasDerivAt nR dR (specialFrequency L))
    (hLeft : HasDerivAt nL dL (specialFrequency L))
    (hsame : nR (specialFrequency L) = nL (specialFrequency L)) :
    Tendsto (fun k => nR k/((darbouxGamma L:ℂ)^2+k^2)-
      nL k/((darbouxGamma L:ℂ)^2+k^2)) (𝓝[≠] specialFrequency L)
      (𝓝 ((dR-dL)/(2*specialFrequency L))) := by
  have h1 := special_transfer_finite_part hL nR dR hR
  have h2 := special_transfer_finite_part hL nL dL hLeft
  rw [hsame] at h1
  convert h1.sub h2 using 1 <;> ring

/-- The physical prefactor cancels the frequency-Jacobian in a pole term.
Set c=2M to read Gtilde(omega)=2M*g(2M*omega). -/
theorem special_pole_frequency_scaling (L : ℝ) (c R omega : ℂ) (hc : c ≠ 0) :
    c*(R/(c*omega-specialFrequency L)) =
      R/(omega-specialFrequency L/c) := by
  field_simp [hc]
  simp only [mul_comm]

/-- Exact physical finite ell=2 constants, with the source exponential
normalization retained. Their lateral Jost identification is not asserted. -/
noncomputable def specialCH2 : ℝ := -(310604/3)*Real.exp (-8)
noncomputable def specialCO2 : ℝ := -(16777216/135)*Real.exp (-8)

/-- Printed finite source formulas, with lambda and N supplied explicitly.
The physical integer-ell dictionary N=2 gamma is separate from this definition. -/
noncomputable def specialC0Finite (lam : ℝ) (N : ℕ) : ℝ :=
  (2*lam-1)*(lam+1)*((N-2).factorial:ℝ)/(3*lam*(N:ℝ)^(N+1))

noncomputable def specialCHFinite (lam : ℝ) (N : ℕ) : ℝ :=
  -Real.exp (-(N:ℝ))*((9/2:ℝ)*
    (∑ j ∈ Finset.range (N-1), (N:ℝ)^(j+1)/(j.factorial:ℝ))+
    3*(2*lam+3)*(N:ℝ)^(N+1)/(N.factorial:ℝ))

noncomputable def specialCOFinite (lam : ℝ) (N : ℕ) : ℝ :=
  -Real.exp (-(N:ℝ))/specialC0Finite lam N

theorem special_ell_two_finite_constants :
    specialCHFinite 2 8 = specialCH2 ∧ specialCOFinite 2 8 = specialCO2 := by
  norm_num [specialCHFinite,specialCOFinite,specialC0Finite,specialCH2,specialCO2,
    Finset.sum_range_succ,Nat.factorial_succ]
  constructor <;> ring

theorem special_ell_two_constant_order : specialCO2 < specialCH2 ∧ specialCH2 < 0 := by
  have he : 0 < Real.exp (-8) := Real.exp_pos _
  unfold specialCO2 specialCH2
  constructor <;> nlinarith

noncomputable def specialFiniteNumerator (L CH CO X Y : ℝ) : ℝ :=
  CH*CO/((CO-CH)*specialXi L X*specialXi L Y)

noncomputable def specialFiniteResidue (L CH CO X Y : ℝ) : ℂ :=
  Complex.I * (specialFiniteNumerator L CH CO X Y/(2*darbouxGamma L):ℝ)

theorem special_finite_residue_normalization {L : ℝ} (hL : 6 ≤ L)
    (CH CO X Y : ℝ) :
    (specialFiniteNumerator L CH CO X Y:ℂ)/(2*specialFrequency L) =
      specialFiniteResidue L CH CO X Y := by
  have hg : (darbouxGamma L:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (special_gamma_positive hL))
  unfold specialFrequency specialFiniteResidue
  push_cast
  field_simp [hg,Complex.I_ne_zero]
  <;> ring_nf
  <;> simp

theorem special_finite_numerator_negative {L CH CO : ℝ} (hL : 6 ≤ L)
    (hCO : CO < CH) (hCH : CH < 0) (X Y : ℝ) :
    specialFiniteNumerator L CH CO X Y < 0 := by
  unfold specialFiniteNumerator
  have hc : CO < 0 := hCO.trans hCH
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hCH hc)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hCO)
      (special_xi_positive hL X)) (special_xi_positive hL Y))

theorem special_finite_residue_nonzero {L CH CO : ℝ} (hL : 6 ≤ L)
    (hCO : CO < CH) (hCH : CH < 0) (X Y : ℝ) :
    specialFiniteResidue L CH CO X Y ≠ 0 := by
  unfold specialFiniteResidue
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (ne_of_lt (div_neg_of_neg_of_pos (special_finite_numerator_negative hL hCO hCH X Y)
      (mul_pos (by norm_num) (special_gamma_positive hL)))))

theorem special_ell_two_residue_nonzero (X Y : ℝ) :
    specialFiniteResidue 6 specialCH2 specialCO2 X Y ≠ 0 :=
  special_finite_residue_nonzero (by norm_num) special_ell_two_constant_order.1
    special_ell_two_constant_order.2 X Y

end RWZ
