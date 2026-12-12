import RWZ.HorizonSplitResidueMeromorphic
import RWZ.PhysicalFrobeniusPropagationControls

namespace RWZ
open Set Filter
open scoped Topology

noncomputable def horizonSplitFreeExpansion : PhysicalHorizonExpansion where
  V := fun _ => 0
  w := fun _ => 0
  C := 1
  R := 1
  continuous := continuous_const
  zero := rfl
  C_pos := by norm_num
  R_pos := by norm_num
  bound := by intro j; simp
  source := by intro X _; simp

theorem horizon_split_free_coeff (s : ℂ) (m : ℕ) (hm : 0 < m) :
    physicalFrobeniusCoeff (fun _ => 0) s m = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp [physical_frobenius_step]

theorem horizon_split_free_euler (s z : ℂ) (k : ℕ) :
    physicalFrobeniusEulerSum (fun _ => 0) s k z = (0:ℂ)^k := by
  unfold physicalFrobeniusEulerSum
  rw [tsum_eq_single 0 (fun m hm => by
    rw [horizon_split_free_coeff s m (Nat.pos_of_ne_zero hm)]; simp)]
  simp [physical_frobenius_unit]

/-- Independent free exponential solution compared by actual IVP uniqueness,
not by evaluating the propagator series against its own summands. -/
theorem horizon_split_free_horizon (s : ℂ) (X : ℝ) :
    canonicalHorizon horizonSplitFreeExpansion s X = Complex.exp (s*(X:ℂ)) := by
  let f := fun Y : ℝ => Complex.exp (s*(Y:ℂ))
  have hf (Y : ℝ) : HasDerivAt f (f Y*s) Y := complex_horizon_exp_derivative s Y
  have hder : deriv f = fun Y => f Y*s := funext (fun Y => (hf Y).deriv)
  have hff (Y : ℝ) : HasDerivAt (deriv f) ((s^2+((0:ℝ):ℂ))*f Y) Y := by
    rw [hder]
    convert (hf Y).mul_const s using 1 <;> simp only [Complex.ofReal_zero,add_zero] <;> ring
  have hp := physical_radial_propagator_reproduces continuous_const s
    (horizonExpansionAnchor horizonSplitFreeExpansion)
    (fun Y => (hf Y).differentiableAt.hasDerivAt) hff X
  have he := congrArg Prod.fst hp
  simpa [canonicalHorizon,continuedHorizon,continuedHorizonState,horizonSplitFreeExpansion,
    physicalFrobeniusHorizon,physicalFrobeniusHorizonState,horizon_split_free_euler,hder,f,mul_comm]
    using he

theorem horizon_split_free_direct_origin (s : ℂ) :
    horizonDirectSplit horizonSplitFreeExpansion s 0 0 = 1/(-2*s) := by
  simp [horizonDirectSplit,horizon_split_free_horizon]

theorem horizon_split_free_sign_control :
    horizonDirectSplit horizonSplitFreeExpansion (1/4) 0 0 = (-2:ℂ) := by
  rw [horizon_split_free_direct_origin]; norm_num

theorem horizon_split_free_wrong_sign_rejected :
    horizonDirectSplit horizonSplitFreeExpansion (1/4) 0 0 ≠ (2:ℂ) := by
  rw [horizon_split_free_sign_control]; norm_num

theorem horizon_split_free_residue (N : ℕ) (X Y : ℝ) :
    horizonDirectResidue horizonSplitFreeExpansion N X Y = 0 := by
  unfold horizonDirectResidue
  rw [show horizonSplitFreeExpansion.w = (fun _ => 0) from rfl,zero_potential_obstruction_control]
  simp

/-- A planted rational simple pole tests N-variable location and denominator
without using the Frobenius coefficient/residue theorem as its oracle. -/
theorem horizon_split_planted_variable_N (N : ℕ) (hN : 0 < N) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*(1/((s+(N:ℂ)/2)*(-2*s))))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (1/(N:ℂ))) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : Tendsto (fun s : ℂ => 1/(-2*s))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (1/(N:ℂ))) := by
    have hd : ContinuousAt (fun s : ℂ => 1/(-2*s)) (-(N:ℂ)/2) := by
      fun_prop (disch := simpa using hn)
    have he : -2*(-(N:ℂ)/2) = (N:ℂ) := by ring
    simpa only [he] using hd.tendsto.mono_left (nhdsWithin_le_nhds (s := {-(N:ℂ)/2}ᶜ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ -(N:ℂ)/2 := hs
  have he : s+(N:ℂ)/2 ≠ 0 := by
    intro hh; apply hs'; linear_combination hh
  simp only [one_div,mul_inv_rev]
  have hh : (s+(N:ℂ)/2)*((-2*s)⁻¹*(s+(N:ℂ)/2)⁻¹) = (-2*s)⁻¹ := by
    calc
      _ = (-2*s)⁻¹*((s+(N:ℂ)/2)*(s+(N:ℂ)/2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ he,mul_one]
  simpa only [one_div,mul_inv_rev] using hh.symm

theorem horizon_split_variable_factor_two_rejected (N : ℕ) (hN : 0 < N) :
    (1/(N:ℂ)) ≠ 2/(N:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  intro he
  field_simp [hn] at he <;> norm_num at he

theorem horizon_split_variable_sign_rejected (N : ℕ) (hN : 0 < N) :
    (1/(N:ℂ)) ≠ -1/(N:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  intro he
  field_simp [hn] at he <;> norm_num at he

theorem horizon_split_k_jacobian_control (N : ℕ) (hN : 0 < N) :
    Tendsto (fun k : ℂ => (k-Complex.I*(-(N:ℂ)/2))*
      (1/(((-Complex.I*k)+(N:ℂ)/2)*(-2*(-Complex.I*k)))))
      (𝓝[≠] (Complex.I*(-(N:ℂ)/2))) (𝓝 (Complex.I/(N:ℂ))) := by
  have h := horizon_split_planted_variable_N N hN
  have hh : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*(1/((s+(N:ℂ)/2)*(-2*s))))
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (1/(N:ℂ))) := by
    simpa only [neg_div,sub_neg_eq_add] using h
  simpa only [mul_one_div] using horizon_residue_s_to_k _ _ _ hh

theorem horizon_basis_wrong_factor_two_rejected (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) :
    horizonBasisWronskian d s X ≠ -s := by
  rw [horizon_basis_wronskian d s X hs0 hs hms]
  intro he
  apply hs0
  linear_combination -he

theorem horizon_basis_wrong_sign_rejected (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) :
    horizonBasisWronskian d s X ≠ 2*s := by
  rw [horizon_basis_wronskian d s X hs0 hs hms]
  intro he
  apply hs0
  linear_combination -(1/4:ℂ)*he

theorem horizon_direct_wrong_pia_factor_two_rejected (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hR : horizonDirectResidue d N X Y ≠ 0) :
    ¬Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonDirectSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (2*horizonDirectResidue d N X Y)) := by
  intro hh
  have he := tendsto_nhds_unique (horizon_direct_pia_residue d N hN X Y) hh
  apply hR
  linear_combination -he

theorem horizon_direct_wrong_nia_sign_rejected (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hR : horizonDirectResidue d N X Y ≠ 0) :
    ¬Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*horizonDirectSplit d s X Y)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) := by
  intro hh
  have he := tendsto_nhds_unique (horizon_direct_nia_residue d N hN X Y) hh
  apply hR
  linear_combination (1/2:ℂ)*he

end RWZ
