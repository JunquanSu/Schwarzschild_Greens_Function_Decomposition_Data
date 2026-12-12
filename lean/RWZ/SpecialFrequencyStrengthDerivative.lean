import RWZ.SpecialFrequencyStrengthDerivativeTransport

/-! Actual cut derivative and bank-state/W frequency identities. The
physical Stokes contour identification and nonzero evaluation remain OPEN.
In particular this facade does NOT assert distinct polar finite parts. -/
namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

theorem strength_derivative_actual_deriv :
    deriv (niaStrengthReal .axial 2) 4 = strengthDerivativeActual :=
  strength_derivative_actual_exists.deriv

theorem strength_derivative_state_W {h u : ℂ → RadialState}
    {h' u' : RadialState} {s : ℂ} (hh : HasDerivAt h h' s) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t => wronskian (h t).1 (h t).2 (u t).1 (u t).2)
      (wronskian h'.1 h'.2 (u s).1 (u s).2+
        wronskian (h s).1 (h s).2 u'.1 u'.2) s := by
  have h0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hh
  have h1 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hh
  have u0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hu
  have u1 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hu
  convert (h0.mul u1).sub (u0.mul h1) using 1
  dsimp [wronskian]
  ring

theorem strength_derivative_actual_jet_W_global (X : ℝ) :
    wronskian (coRealU X) (coRealPrime X)
      ((strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1)
      ((strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2) =
      8*Complex.I*(strengthDerivativeActual:ℂ) := by
  have hδ := strength_derivative_bank_xi_global X
  have h0 := congrArg Prod.fst hδ
  have h1 := congrArg Prod.snd hδ
  change (strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*(specialXi 6 X:ℂ) at h0
  change (strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*((deriv (specialXi 6) X:ℝ):ℂ) at h1
  rw [wronskian,h0,h1]
  have hw := co_xi_wronskian X
  linear_combination Complex.I*(strengthDerivativeActual:ℂ)/4*hw

/-- Frequency derivative difference of the ACTUAL full RW denominator.
The common selected horizon germ contributes no bank difference. -/
theorem strength_derivative_actual_W_difference :
    deriv (bankDerivativeW 1) (-4)-deriv (bankDerivativeW (-1)) (-4) =
      Complex.I*(strengthDerivativeActual:ℂ)*chSelected 6 8/28 := by
  have hh := (bank_derivative_horizon_analytic 0).differentiableAt.hasDerivAt
  have hd (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      deriv (bankDerivativeW σ) (-4) =
        wronskian (deriv (bankDerivativeHorizonState 0) (-4)).1
          (deriv (bankDerivativeHorizonState 0) (-4)).2 (coRealU 0) (coRealPrime 0)+
        wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0)
          (strengthDerivativeJet σ 0).1 (strengthDerivativeJet σ 0).2 := by
    have hu := (bank_derivative_UP_disk .axial 2 (by norm_num) hσ 0 (-4) (by simp)).differentiableAt.hasDerivAt
    have hs := (strength_derivative_state_W hh hu).deriv
    change deriv (bankDerivativeW σ) (-4) = _ at hs
    rw [bank_derivative_horizon_at_AS,bank_derivative_UP_at_AS .axial 2 (by norm_num) hσ,
      co_actual_global_state hσ] at hs
    exact hs
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl)]
  have hδ := strength_derivative_bank_xi_global 0
  have h0 := congrArg Prod.fst hδ
  have h1 := congrArg Prod.snd hδ
  change (strengthDerivativeJet 1 0).1-(strengthDerivativeJet (-1) 0).1 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*(specialXi 6 0:ℂ) at h0
  change (strengthDerivativeJet 1 0).2-(strengthDerivativeJet (-1) 0).2 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*((deriv (specialXi 6) 0:ℝ):ℂ) at h1
  have hdf := full_kernel_DF 0
  have hn : (specialXi 6 0:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) 0).ne'
  have hxi : ((deriv (specialXi 6) 0:ℝ):ℂ) =
      -physicalDarbouxU 6 0*(specialXi 6 0:ℂ) := by
    rw [(special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) 0).deriv]
    push_cast
    rfl
  have hw : wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0)
      (specialXi 6 0:ℂ) ((deriv (specialXi 6) 0:ℝ):ℂ) = -chSelected 6 8/7 := by
    rw [wronskian,hxi]
    have hmul := (eq_div_iff (mul_ne_zero (by norm_num : (7:ℂ)≠0) hn)).mp hdf
    linear_combination -hmul/7
  have he : wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0)
      (strengthDerivativeJet 1 0).1 (strengthDerivativeJet 1 0).2-
      wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0)
      (strengthDerivativeJet (-1) 0).1 (strengthDerivativeJet (-1) 0).2 =
      Complex.I*(strengthDerivativeActual:ℂ)*chSelected 6 8/28 := by
    calc
      _ = wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0)
          ((strengthDerivativeJet 1 0).1-(strengthDerivativeJet (-1) 0).1)
          ((strengthDerivativeJet 1 0).2-(strengthDerivativeJet (-1) 0).2) := by simp [wronskian]; ring
      _ = _ := by
        rw [h0,h1]
        dsimp [wronskian] at hw ⊢
        linear_combination (-Complex.I*(strengthDerivativeActual:ℂ)/4)*hw
  linear_combination he

/-- An exact nonvanishing reduction, not an assertion that either side
has been evaluated. The W derivatives use the SELECTED physical germs. -/
theorem strength_derivative_W_nonzero_iff :
    deriv (bankDerivativeW 1) (-4)-deriv (bankDerivativeW (-1)) (-4) ≠ 0 ↔
      strengthDerivativeActual ≠ 0 := by
  rw [strength_derivative_actual_W_difference]
  simp [mul_ne_zero_iff,ch_exact_actual_ch_nonzero,Complex.I_ne_zero]

end RWZ
