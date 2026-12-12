import RWZ.GeneralASStokesContourResidueConsumer
import RWZ.GeneralASStokesContourWDerivative
import RWZ.GeneralASStokesContourPolarJets

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- Actual general finite-part difference. Unlike the older ell2
numerator, waePolarNumerator is already scaled and has no extra8 factor. -/
theorem gasc_actual_finite_part_difference (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    waePolarFinitePart ell 1 X Y-waePolarFinitePart ell (-1) X Y=
      -waeZResidue ell X Y/(ghcActualW ell:ℂ)*
        (Complex.I*(gascQPrime ell:ℂ)*(ghcActualCH ell:ℂ)/
          (((multipoleL ell-2:ℝ):ℂ)*((multipoleL ell+1:ℝ):ℂ))) := by
  let A := fun s:ℂ => (waeHState ell (min X Y) s).2+
    physicalDarbouxU (multipoleL ell) (min X Y)*(waeHState ell (min X Y) s).1
  let B := fun σ:ℝ => fun s:ℂ => (bankDerivativeUPState .polar ell σ s (max X Y)).1
  have hH := wae_hstate_analytic ell hell (min X Y)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have hA : AnalyticAt ℂ A (waeAS ell) := h1.add (analyticAt_const.mul h0)
  have hB (σ:ℝ) (hσ:σ=1 ∨ σ=-1) : AnalyticAt ℂ (B σ) (waeAS ell) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (wae_up_germ_analytic .polar ell hell hσ (max X Y))
  have hb0 : B 1 (waeAS ell)=B (-1) (waeAS ell) := by
    dsimp only [B]
    rw [wae_up_germ_at_AS .polar ell hell (Or.inl rfl),wae_up_germ_at_AS .polar ell hell (Or.inr rfl),
      wae_zup_global ell hell (Or.inl rfl),wae_zup_global ell hell (Or.inr rfl)]
  have hb1 : deriv (B 1) (waeAS ell)=deriv (B (-1)) (waeAS ell) := by
    have hd (σ:ℝ) (hσ:σ=1 ∨ σ=-1) :
        deriv (B σ) (waeAS ell)=(gascPolarJet ell σ (max X Y)).1 :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (waeAS ell)
        (wae_up_germ_analytic .polar ell hell hσ (max X Y)).differentiableAt.hasDerivAt).deriv
    rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),gasc_polar_jets_equal ell hell]
  have hW0 : waeWGerm ell 1 (waeAS ell)=waeWGerm ell (-1) (waeAS ell) := by
    rw [wae_wgerm_at_AS ell hell (Or.inl rfl),wae_wgerm_at_AS ell hell (Or.inr rfl)]
  have hn : waeWGerm ell 1 (waeAS ell)≠0 := by
    rw [wae_wgerm_at_AS ell hell (Or.inl rfl)]
    exact Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)
  have hh := strength_contour_quotient_jets hA.differentiableAt
    (hB 1 (Or.inl rfl)).differentiableAt (hB (-1) (Or.inr rfl)).differentiableAt
    (wae_wgerm_analytic ell hell (Or.inl rfl)).differentiableAt
    (wae_wgerm_analytic ell hell (Or.inr rfl)).differentiableAt hb0 hb1 hW0 hn
  change waePolarFinitePart ell 1 X Y-waePolarFinitePart ell (-1) X Y=
    -waePolarNumerator ell 1 X Y (waeAS ell)/waeWGerm ell 1 (waeAS ell)*
      (deriv (waeWGerm ell 1) (waeAS ell)-deriv (waeWGerm ell (-1)) (waeAS ell)) at hh
  rw [wae_polar_numerator_at_AS ell hell (Or.inl rfl),
    wae_wgerm_at_AS ell hell (Or.inl rfl),gasc_actual_W_difference ell hell] at hh
  exact hh

/-- Actual distinct polar finite parts for every integer ell>=2 and all
finite real X,Y. The nonzero slope is proved from actual physical contours. -/
theorem gasc_actual_finite_parts_distinct (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    waePolarFinitePart ell 1 X Y≠waePolarFinitePart ell (-1) X Y := by
  apply sub_ne_zero.mp
  rw [gasc_actual_finite_part_difference ell hell]
  have hq : gascQPrime ell≠0 := by
    rw [←gasc_actual_q_derivative ell hell]
    exact gasc_actual_qprime_nonzero ell hell
  have hb : ((multipoleL ell-2:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hp : ((multipoleL ell+1:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  exact mul_ne_zero
    (div_ne_zero (neg_ne_zero.mpr (wae_polar_residue_nonzero ell hell X Y))
      (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)))
    (div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hq))
      (Complex.ofReal_ne_zero.mpr (ghc_actual_ch_negative ell hell).ne)) (mul_ne_zero hb hp))

theorem gasc_finite_part_scalar (c b p w x y q:ℂ) (hb:b≠0) :
    -(c/(p*b*w)*(b/x)*(b/y))/w*(Complex.I*q*c/(b*p))=
      -Complex.I*q*c^2/(p^2*w^2*x*y) := by
  let K : ℂ := -Complex.I*q*c^2*(p⁻¹)^2*(w⁻¹)^2*x⁻¹*y⁻¹
  calc
    _ = (b*b⁻¹)*(b*b⁻¹)*K := by
      dsimp [K]
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
      ring
    _ = K := by rw [mul_inv_cancel₀ hb]; simp
    _ = _ := by
      dsimp [K]
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
      ring

/-- Exact separated difference in the real-nu derivative convention;
article alpha1=-qprime has positive sign. This includes X=Y. -/
theorem gasc_actual_finite_part_exact (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    waePolarFinitePart ell 1 X Y-waePolarFinitePart ell (-1) X Y=
      -Complex.I*((deriv (niaStrengthReal .axial ell) (gascGamma ell):ℝ):ℂ)*(ghcActualCH ell:ℂ)^2/
        (((multipoleL ell+1:ℝ):ℂ)^2*(ghcActualW ell:ℂ)^2*
          (specialXi (multipoleL ell) X:ℂ)*(specialXi (multipoleL ell) Y:ℂ)) := by
  rw [gasc_actual_finite_part_difference ell hell,wae_polar_residue_separated ell hell,
    gasc_actual_q_derivative ell hell]
  dsimp only [waeZUp]
  have hx : (specialXi (multipoleL ell) X:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) X).ne'
  have hy : (specialXi (multipoleL ell) Y:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) Y).ne'
  have hb : ((multipoleL ell-2:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hp : ((multipoleL ell+1:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hw : (ghcActualW ell:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)
  exact gasc_finite_part_scalar _ _ _ _ _ _ _ hb

theorem gasc_actual_distinct_bank_limits (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    (Tendsto (fun s => ContinuedUP.green .polar ell hell 1 s X Y-waeZResidue ell X Y/(s-waeAS ell))
      (𝓝[ExteriorJost.rayDampingDomain 1] (waeAS ell)) (𝓝 (waePolarFinitePart ell 1 X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .polar ell hell (-1) s X Y-waeZResidue ell X Y/(s-waeAS ell))
      (𝓝[ExteriorJost.rayDampingDomain (-1)] (waeAS ell)) (𝓝 (waePolarFinitePart ell (-1) X Y))) ∧
    waePolarFinitePart ell 1 X Y≠waePolarFinitePart ell (-1) X Y :=
  ⟨wae_polar_both_finite_parts ell hell X Y,gasc_actual_finite_parts_distinct ell hell X Y⟩

end RWZ
