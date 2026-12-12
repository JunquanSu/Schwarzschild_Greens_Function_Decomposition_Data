import RWZ.SpecialFrequencyCH

namespace RWZ
open PowerSeries Finset

/-- The Euler Lagrange identity; its resonant coefficient annihilates the
Wronskian term. No endpoint or selected coefficient is assumed here. -/
theorem ghc_lagrange_identity (w : ℕ → ℂ) (N : ℕ) (A D : PowerSeries ℂ) :
    A*physicalFrobeniusOperator w (-(N:ℂ)/2) D -
      D*physicalFrobeniusOperator w (-(N:ℂ)/2) A =
    physicalEuler (A*physicalEuler D-D*physicalEuler A)-
      C ℂ (N:ℂ)*(A*physicalEuler D-D*physicalEuler A) := by
  have hsub (B E : PowerSeries ℂ) : physicalEuler (B-E)=physicalEuler B-physicalEuler E := by
    simp [physicalEuler,mul_sub]
  rw [hsub,physical_euler_mul,physical_euler_mul]
  unfold physicalFrobeniusOperator
  rw [show 2*(-(N:ℂ)/2)=-(N:ℂ) by ring]
  simp only [map_neg]
  ring

/-- Any formal Lagrange identity has zero coefficient at its resonance. -/
theorem ghc_resonant_lagrange_coefficient (w : ℕ → ℂ) (N : ℕ)
    (A D : PowerSeries ℂ) (hA : physicalFrobeniusOperator w (-(N:ℂ)/2) A=0) :
    coeff ℂ N (A*physicalFrobeniusOperator w (-(N:ℂ)/2) D)=0 := by
  have h := congrArg (coeff ℂ N) (ghc_lagrange_identity w N A D)
  simp only [hA,mul_zero,sub_zero,map_sub,physical_euler_coeff,coeff_C_mul,sub_self] at h
  exact h

/-- A product against a unit series preserves the first possibly nonzero
coefficient, with all indices explicitly bounded by N. -/
theorem ghc_first_product_coefficient (A E : PowerSeries ℂ) (N : ℕ)
    (hA : coeff ℂ 0 A=1) (hE : ∀ m<N, coeff ℂ m E=0) :
    coeff ℂ N (A*E)=coeff ℂ N E := by
  rw [mul_comm A E,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_range_succ]
  have hz : (∑ j ∈ range N, coeff ℂ j E*coeff ℂ (N-j) A)=0 := by
    apply sum_eq_zero
    intro j hj
    rw [hE j (mem_range.mp hj),zero_mul]
  rw [hz,Nat.sub_self,hA,mul_one,zero_add]

theorem ghc_zero_unit_convolution (w : ℕ → ℂ) (D : PowerSeries ℂ)
    (hw : w 0=0) (hd : coeff ℂ 0 D=0) (m : ℕ) (hm : 0<m) :
    coeff ℂ m (mk w*D)=∑ j ∈ Ico 1 m, w (m-j)*coeff ℂ j D := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  simp only [coeff_mk,Nat.sub_self,hw,mul_zero,add_zero]
  rw [←sum_range_add_sum_Ico _ (show 1≤m from hm)]
  simp only [sum_range_one,Nat.sub_zero,hd,zero_mul,zero_add]
  apply sum_congr rfl
  intro j hj
  ring

noncomputable def ghcSeedSeries (L : ℝ) : PowerSeries ℂ :=
  mk (physicalTaylorCoeff (miracleSeed L))

noncomputable def ghcDerivativeSeries (L : ℝ) (N : ℕ) : PowerSeries ℂ :=
  mk (selectionPrefixDerivative (physicalRWCoeff L) N)

noncomputable def ghcDerivativeResidual (L : ℝ) (N : ℕ) : PowerSeries ℂ :=
  physicalFrobeniusOperator (physicalRWCoeff L) (-(N:ℂ)/2) (ghcDerivativeSeries L N)+
    C ℂ 2*physicalEuler (ghcSeedSeries L)

theorem ghc_seed_formal_solution {L : ℝ} (hL : 6≤L) (N : ℕ)
    (hfreq : (N:ℝ)=2*darbouxGamma L) :
    physicalFrobeniusOperator (physicalRWCoeff L) (-(N:ℂ)/2) (ghcSeedSeries L)=0 := by
  ext m
  by_cases hm : m=0
  · subst m
    simp [physicalFrobeniusOperator,physical_euler_coeff,ghcSeedSeries,
      coeff_zero_eq_constantCoeff,physical_rw_coeff_zero,physicalEuler]
  · have hp : 0<m := Nat.pos_of_ne_zero hm
    rw [physical_operator_coeff _ _ _ (physical_rw_coeff_zero L)
      (by simpa [ghcSeedSeries] using miracle_seed_taylor_unit hL) hp]
    simp only [ghcSeedSeries,coeff_mk,map_zero]
    rw [show (m:ℂ)+2*(-(N:ℂ)/2)=(m:ℂ)-(N:ℂ) by ring,
      miracle_seed_recurrence hL N hfreq m hp,sub_self]

theorem ghc_derivative_residual_low {L : ℝ} (hL : 6≤L) (N m : ℕ)
    (hfreq : (N:ℝ)=2*darbouxGamma L) (hm : m<N) :
    coeff ℂ m (ghcDerivativeResidual L N)=0 := by
  by_cases hm0 : m=0
  · subst m
    simp [ghcDerivativeResidual,physicalFrobeniusOperator,physical_euler_coeff,
      ghcDerivativeSeries,coeff_zero_eq_constantCoeff,selection_prefix_derivative_zero,physicalEuler]
  have hmp : 0<m := Nat.pos_of_ne_zero hm0
  have hd : (m:ℂ)*((m:ℂ)-(N:ℂ))≠0 :=
    mul_ne_zero (by exact_mod_cast hm0) (sub_ne_zero.mpr (by exact_mod_cast hm.ne))
  have hs := (eq_div_iff hd).mp
    (selection_prefix_derivative_step (physicalRWCoeff L) N m hmp hm)
  rw [←miracle_actual_rw_prefix hL N hfreq m hm] at hs
  rw [ghcDerivativeResidual,physicalFrobeniusOperator,map_add,map_sub,map_add,
    coeff_C_mul,physical_euler_coeff,physical_euler_coeff,coeff_C_mul,physical_euler_coeff,
    ghc_zero_unit_convolution _ _ (physical_rw_coeff_zero L)
      (by simp [ghcDerivativeSeries,selection_prefix_derivative_zero]) m hmp]
  simp only [ghcDerivativeSeries,ghcSeedSeries,coeff_mk] at *
  linear_combination hs

theorem ghc_derivative_residual_resonant {L : ℝ} (hL : 6≤L) (N : ℕ)
    (hN : 0<N) (hfreq : (N:ℝ)=2*darbouxGamma L) :
    coeff ℂ N (ghcDerivativeResidual L N)=
      2*(N:ℂ)*(physicalTaylorCoeff (miracleSeed L) N-selectionCoeff (physicalRWCoeff L) N N) := by
  have hn : 2*(N:ℂ)≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast hN.ne')
  have hs := (eq_div_iff hn).mp (selection_actual_rw_explicit_prefix hL N hN hfreq)
  rw [ghcDerivativeResidual,physicalFrobeniusOperator,map_add,map_sub,map_add,
    coeff_C_mul,physical_euler_coeff,physical_euler_coeff,coeff_C_mul,physical_euler_coeff,
    ghc_zero_unit_convolution _ _ (physical_rw_coeff_zero L)
      (by simp [ghcDerivativeSeries,selection_prefix_derivative_zero]) N hN]
  simp only [ghcDerivativeSeries,ghcSeedSeries,coeff_mk]
  linear_combination hs

/-- Actual removable finite selector extracted from a finite seed-square
coefficient. It is not a residue or CH formula supplied as a premise. -/
theorem ghc_actual_delta_square {L : ℝ} (hL : 6≤L) (N : ℕ)
    (hN : 0<N) (hfreq : (N:ℝ)=2*darbouxGamma L) :
    chDelta L N= -(coeff ℂ N (ghcSeedSeries L*ghcSeedSeries L))/2 := by
  have hlag := ghc_resonant_lagrange_coefficient (physicalRWCoeff L) N
    (ghcSeedSeries L) (ghcDerivativeSeries L N) (ghc_seed_formal_solution hL N hfreq)
  have hp := ghc_first_product_coefficient (ghcSeedSeries L) (ghcDerivativeResidual L N) N
    (by simpa [ghcSeedSeries] using miracle_seed_taylor_unit hL)
    (fun m hm => ghc_derivative_residual_low hL N m hfreq hm)
  have he : ghcSeedSeries L*(C ℂ 2*physicalEuler (ghcSeedSeries L))=
      physicalEuler (ghcSeedSeries L*ghcSeedSeries L) := by
    rw [physical_euler_mul]
    simp only [map_ofNat]
    ring
  change coeff ℂ N (ghcSeedSeries L*(physicalFrobeniusOperator (physicalRWCoeff L)
    (-(N:ℂ)/2) (ghcDerivativeSeries L N)+C ℂ 2*physicalEuler (ghcSeedSeries L))) = _ at hp
  rw [mul_add,map_add,hlag,zero_add,he,physical_euler_coeff,
    ghc_derivative_residual_resonant hL N hN hfreq] at hp
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  dsimp [chDelta]
  apply mul_left_cancel₀ hn
  linear_combination hp/2

theorem ghc_actual_ch_square {L : ℝ} (hL : 6≤L) (N : ℕ)
    (hN : 0<N) (hfreq : (N:ℝ)=2*darbouxGamma L) :
    chSelected L N= -(N:ℂ)*((L+1:ℝ):ℂ)^2*(-1)^N/2*
      (∑ j ∈ range (N+1), physicalTaylorCoeff (miracleSeed L) j*
        physicalTaylorCoeff (miracleSeed L) (N-j)) := by
  rw [chSelected,ghc_actual_delta_square hL N hN hfreq,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ghcSeedSeries,coeff_mk]
  ring

end RWZ
