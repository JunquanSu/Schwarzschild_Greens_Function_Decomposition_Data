import RWZ.SpecialFrequencyStrengthContourPolarJets

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- Ordinary quotient differentiation, with the common numerator jet
and the common nonzero denominator explicitly accounted for. -/
theorem strength_contour_quotient_jets {a b c d e : ℂ → ℂ} {s : ℂ}
    (ha : DifferentiableAt ℂ a s) (hb : DifferentiableAt ℂ b s)
    (hc : DifferentiableAt ℂ c s) (hd : DifferentiableAt ℂ d s)
    (he : DifferentiableAt ℂ e s) (hb0 : b s=c s)
    (hb1 : deriv b s=deriv c s) (hd0 : d s=e s) (hn : d s≠0) :
    deriv (fun z => a z*b z/d z) s-deriv (fun z => a z*c z/e z) s =
      -(a s*b s/d s)/d s*(deriv d s-deriv e s) := by
  have hen : e s≠0 := by rw [←hd0]; exact hn
  rw [((ha.hasDerivAt.mul hb.hasDerivAt).div hd.hasDerivAt hn).deriv,
    ((ha.hasDerivAt.mul hc.hasDerivAt).div he.hasDerivAt hen).deriv]
  rw [←hb0,←hb1,←hd0]
  field_simp
  <;> ring

/-- ACTUAL full numerator jets. The horizon germ and both polar UP jets
cancel; only the independently proved actual RW denominator difference
remains. This uses the selected horizon extension, never raw a_N(s0). -/
theorem strength_contour_actual_numerator_difference (X Y : ℝ) :
    bankDerivativeNumeratorFirst 1 X Y-bankDerivativeNumeratorFirst (-1) X Y =
      -(8*fullKernelZResidue X Y)/((700009:ℂ)/917504)*
        (Complex.I*(strengthDerivativeActual:ℂ)*chSelected 6 8/28) := by
  let A := fun s:ℂ => (4-s)*((bankDerivativeHorizonState (min X Y) s).2+
    physicalDarbouxU 6 (min X Y)*(bankDerivativeHorizonState (min X Y) s).1)
  let B := fun σ:ℝ => fun s:ℂ => (bankDerivativeUPState .polar 2 σ s (max X Y)).1
  have hH := bank_derivative_horizon_analytic (min X Y)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have hA : AnalyticAt ℂ A (-4) :=
    (analyticAt_const.sub analyticAt_id).mul (h1.add (analyticAt_const.mul h0))
  have hB (σ:ℝ) (hσ:σ=1 ∨ σ=-1) : AnalyticAt ℂ (B σ) (-4) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      (bank_derivative_UP_disk .polar 2 (by norm_num) hσ (max X Y) (-4) (by simp))
  have hb0 : B 1 (-4)=B (-1) (-4) := by
    dsimp only [B]
    rw [bank_derivative_UP_at_AS .polar 2 (by norm_num) (Or.inl rfl),
      bank_derivative_UP_at_AS .polar 2 (by norm_num) (Or.inr rfl),
      full_kernel_ZUp_global (Or.inl rfl),full_kernel_ZUp_global (Or.inr rfl)]
  have hb1 : deriv (B 1) (-4)=deriv (B (-1)) (-4) := by
    have hd (σ:ℝ) (hσ:σ=1 ∨ σ=-1) :
        deriv (B σ) (-4)=(strengthContourPolarJet σ (max X Y)).1 :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (-4)
        (bank_derivative_UP_disk .polar 2 (by norm_num) hσ (max X Y) (-4) (by simp)).differentiableAt.hasDerivAt).deriv
    rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),strength_contour_polar_jets_equal]
  have hW0 : bankDerivativeW 1 (-4)=bankDerivativeW (-1) (-4) := by
    rw [bank_derivative_W_at_AS (Or.inl rfl),bank_derivative_W_at_AS (Or.inr rfl)]
  have hn : bankDerivativeW 1 (-4)≠0 := by rw [bank_derivative_W_at_AS (Or.inl rfl)]; norm_num
  have hh := strength_contour_quotient_jets hA.differentiableAt
    (hB 1 (Or.inl rfl)).differentiableAt (hB (-1) (Or.inr rfl)).differentiableAt
    (bank_derivative_W_analytic (Or.inl rfl)).differentiableAt
    (bank_derivative_W_analytic (Or.inr rfl)).differentiableAt hb0 hb1 hW0 hn
  change bankDerivativeNumeratorFirst 1 X Y-bankDerivativeNumeratorFirst (-1) X Y =
    -bankDerivativeNumerator 1 X Y (-4)/bankDerivativeW 1 (-4)*
      (deriv (bankDerivativeW 1) (-4)-deriv (bankDerivativeW (-1)) (-4)) at hh
  rw [bank_derivative_numerator_at_AS (Or.inl rfl),
    bank_derivative_W_at_AS (Or.inl rfl),strength_derivative_actual_W_difference] at hh
  exact hh

/-- The actual finite-part difference for ALL finite X,Y, including the
diagonal. Source jump +1 and right-minus-left are inherited unchanged. -/
theorem strength_contour_actual_finite_part_difference (X Y : ℝ) :
    bankDerivativeFinitePart 1 X Y-bankDerivativeFinitePart (-1) X Y =
      -fullKernelZResidue X Y/((700009:ℂ)/917504)*
        (Complex.I*(strengthDerivativeActual:ℂ)*chSelected 6 8/28) := by
  rw [bank_derivative_finite_part_difference,strength_contour_actual_numerator_difference]
  ring

/-- Distinctness follows from the ACTUAL nonzero Stokes derivative,
not merely from the common pole or the zero value of the RW strength. -/
theorem strength_contour_actual_finite_parts_distinct (X Y : ℝ) :
    bankDerivativeFinitePart 1 X Y≠bankDerivativeFinitePart (-1) X Y := by
  apply sub_ne_zero.mp
  rw [strength_contour_actual_finite_part_difference]
  have hq : strengthDerivativeActual≠0 := by
    rw [←strength_derivative_actual_deriv]
    exact strength_contour_actual_qprime_nonzero
  exact mul_ne_zero
    (div_ne_zero (neg_ne_zero.mpr (full_kernel_Z_residue_nonzero X Y)) (by norm_num))
    (div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hq))
      ch_exact_actual_ch_nonzero) (by norm_num))

/-- Exact actual separated finite-part jump, in the real-nu derivative
normalization. The article coefficient alpha1 is -qprime, so the sign
agrees with its positive-i formula. All finite X,Y are allowed. -/
theorem strength_contour_actual_finite_part_exact (X Y : ℝ) :
    bankDerivativeFinitePart 1 X Y-bankDerivativeFinitePart (-1) X Y =
      -Complex.I*((deriv (niaStrengthReal .axial 2) (4:ℝ):ℝ):ℂ)*(chSelected 6 8)^2/
        (49*((700009:ℂ)/917504)^2*(specialXi 6 X:ℂ)*(specialXi 6 Y:ℂ)) := by
  rw [strength_contour_actual_finite_part_difference,full_kernel_Z_residue_separated,
    strength_derivative_actual_deriv]
  dsimp [fullKernelZUp]
  have hx : (specialXi 6 X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  have hy : (specialXi 6 Y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) Y).ne'
  field_simp [hx,hy] <;> ring_nf <;> field_simp [hx,hy] <;> ring

/-- Both literal ContinuedUP polar bank limits and their distinct finite
values. The common pole is subtracted in s=-ik, and the source convention
is inherited from the frozen actual full-kernel theorem. -/
theorem strength_contour_actual_distinct_bank_limits (X Y : ℝ) :
    (Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) 1 s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[ExteriorJost.rayDampingDomain 1] (-4:ℂ))
      (𝓝 (bankDerivativeFinitePart 1 X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) (-1) s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[ExteriorJost.rayDampingDomain (-1)] (-4:ℂ))
      (𝓝 (bankDerivativeFinitePart (-1) X Y))) ∧
    bankDerivativeFinitePart 1 X Y≠bankDerivativeFinitePart (-1) X Y :=
  ⟨bank_derivative_both_finite_parts X Y,strength_contour_actual_finite_parts_distinct X Y⟩

end RWZ
