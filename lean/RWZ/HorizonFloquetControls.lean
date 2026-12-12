import RWZ.HorizonFloquet
import RWZ.PhysicalHorizonDiskControls

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_floquet_control_frequency_inverse (s : ℂ) : -Complex.I*(Complex.I*s) = s := by
  simp [←mul_assoc]

theorem horizon_floquet_control_frequency (s : ℂ) :
    horizonFloquetMultiplier s = Complex.exp ((2*(Real.pi:ℂ))*(Complex.I*s)) ∧
    horizonFloquetMultiplier (-s) = Complex.exp (-(2*(Real.pi:ℂ))*(Complex.I*s)) := by
  constructor <;> unfold horizonFloquetMultiplier <;> congr 1 <;> ring

theorem horizon_floquet_control_quarter_phase : horizonFloquetMultiplier (1/4) = Complex.I := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*(1/4) = (Real.pi:ℂ)/2*Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

theorem horizon_floquet_control_negative_quarter_phase : horizonFloquetMultiplier (-(1/4)) = -Complex.I := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*(-(1/4)) = -(2*(Real.pi:ℂ)*Complex.I*(1/4)) by ring,
    Complex.exp_neg]
  change (horizonFloquetMultiplier (1/4))⁻¹ = -Complex.I
  rw [horizon_floquet_control_quarter_phase]
  norm_num

theorem horizon_floquet_control_orientation_rejected :
    horizonFloquetMultiplier (1/4) ≠ horizonFloquetMultiplier (-(1/4)) := by
  rw [horizon_floquet_control_quarter_phase,horizon_floquet_control_negative_quarter_phase]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem horizon_floquet_control_path_orientation (h t : ℝ) :
    ¬ HasDerivAt (horizonFloquetPath h) (-Complex.I) t := by
  intro hd
  have he := (horizon_floquet_path_derivative h t).unique hd
  have hi := congrArg Complex.im he
  norm_num at hi

/-- Exact evaluation from the zero-potential coefficient sequence. -/
theorem horizon_floquet_control_free_derivative (s X : ℂ) :
    physicalFrobeniusHorizonState (fun _ => 0) s X = s*Complex.exp (s*X) := by
  have h0 : physicalFrobeniusEulerSum (fun _ => 0) s 0 (-Complex.exp X) = 1 := by
    rw [physicalFrobeniusEulerSum,tsum_eq_single 0]
    · simp [physical_frobenius_zero_potential_coeff]
    · intro m hm
      simp [physical_frobenius_zero_potential_coeff,hm]
  have h1 : physicalFrobeniusEulerSum (fun _ => 0) s 1 (-Complex.exp X) = 0 := by
    rw [physicalFrobeniusEulerSum,tsum_eq_single 0]
    · simp [physical_frobenius_zero_potential_coeff]
    · intro m hm
      simp [physical_frobenius_zero_potential_coeff,hm]
  rw [physicalFrobeniusHorizonState,h0,h1]
  ring

/-- Independent elementary exponential solution fed into the ACTUAL free
Peano--Baker operator. It checks propagation orientation and normalization. -/
theorem horizon_floquet_control_free_propagation (k : ℂ) (T : ℝ) (hT : 0 ≤ T) :
    propagationSeries (horizonMonodromyGenerator k (fun _ => 0)) T ((1:ℂ),1) =
      Complex.exp (k*(T:ℂ)) • ((1:ℂ),1) := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (k*(u:ℂ)))
      (k*Complex.exp (k*(t:ℂ))) t := by
    convert ((hasDerivAt_id t).ofReal_comp.const_mul k).cexp using 1 <;> simp <;> ring
  have he := horizon_floquet_propagation_unique k (w := fun _ => 0) continuous_const hd
    (fun t => by simpa using hd t) T hT
  simpa only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Prod.smul_mk,smul_eq_mul,mul_one] using he

theorem horizon_floquet_control_paper_row (u up s : ℂ) :
    (u,up/(Complex.I*(Complex.I*s))) = (u,-(up/s)) := by
  simp [←mul_assoc,div_neg]

/-- The paper convention flips the ENTIRE second row, hence determinant +2. -/
theorem horizon_floquet_control_paper_determinant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) (X : ℝ) :
    (horizonFloquetCanonicalState p ell hell s s X).1*
      (-(horizonFloquetCanonicalState p ell hell s (-s) X).2)-
    (-(horizonFloquetCanonicalState p ell hell s s X).2)*
      (horizonFloquetCanonicalState p ell hell s (-s) X).1 = 2 := by
  have hd := horizon_floquet_canonical_determinant p ell hell s hs0 hs hms X
  linear_combination -hd

/-- Dividing ONLY the companion by -s is not a row-convention change.
In the exact free model the resulting two columns have determinant ZERO. -/
theorem horizon_floquet_control_wrong_companion_free (s X : ℂ) (hs : s ≠ 0) :
    physicalFrobeniusHorizon (fun _ => 0) s X*
      (physicalFrobeniusHorizonState (fun _ => 0) (-s) X/(-s))-
    (physicalFrobeniusHorizonState (fun _ => 0) s X/s)*
      physicalFrobeniusHorizon (fun _ => 0) (-s) X = 0 := by
  rw [physical_frobenius_zero_potential_horizon,physical_frobenius_zero_potential_horizon,
    horizon_floquet_control_free_derivative,horizon_floquet_control_free_derivative]
  field_simp

theorem horizon_floquet_control_positive_determinant_rejected (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) (X : ℝ) :
    (horizonFloquetCanonicalState p ell hell s s X).1*
      (horizonFloquetCanonicalState p ell hell s (-s) X).2-
    (horizonFloquetCanonicalState p ell hell s s X).2*
      (horizonFloquetCanonicalState p ell hell s (-s) X).1 ≠ 2 := by
  rw [horizon_floquet_canonical_determinant p ell hell s hs0 hs hms X]
  norm_num

theorem horizon_floquet_control_quarter_nonresonant :
    HorizonNonresonant (1/4:ℂ) ∧ HorizonNonresonant (-(1/4:ℂ)) := by
  constructor <;> intro m hm he
  · have hr := congrArg Complex.re he
    norm_num at hr
    have hn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  · have hr := congrArg Complex.re he
    norm_num at hr
    have hn : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith

theorem horizon_floquet_control_resonant_companion : ¬ HorizonNonresonant (-(1/2:ℂ)) := by
  intro he
  exact he 1 (by omega) (by norm_num)

end RWZ
