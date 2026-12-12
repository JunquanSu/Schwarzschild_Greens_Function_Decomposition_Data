import RWZ.SpecialFrequencyFullKernelPole

/-! Exact actual derivative representation, and its conditional limit
instrument. Actual bank derivative existence/difference is NOT asserted.
A common nonzero pole alone never proves distinct finite parts. -/
namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1400000

/-- The numerator is built from actual canonical RW rows, actual polar UP
and actual RW W. The assigned center is the DERIVED common limit 8R.
This filling is not a premise of the pole or physical family identification. -/
noncomputable def fullKernelNumerator (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  if s = -4 then 8*fullKernelZResidue X Y else
    (4-s)*(deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value (min X Y)+
      physicalDarbouxU 6 (min X Y)*(ContinuedUP.incoming .axial 2 (by norm_num) s).value (min X Y))*
      ContinuedUP.value .polar 2 σ s (max X Y)/ContinuedUP.fullW .axial 2 (by norm_num) σ s

theorem full_kernel_numerator_center (σ : ℝ) (X Y : ℝ) :
    fullKernelNumerator σ (-4) X Y = 8*fullKernelZResidue X Y := by simp [fullKernelNumerator]

theorem full_kernel_numerator_identity {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) (X Y : ℝ) :
    fullKernelNumerator σ s X Y = (16-s^2)*ContinuedUP.green .polar 2 (by norm_num) σ s X Y := by
  have hs : s ≠ -4 := by
    intro he; subst s; norm_num [rayDampingDomain,damping,speed,Complex.mul_re] at hd
  rw [fullKernelNumerator,if_neg hs,←full_kernel_incoming_parity hσ (min X Y) hd,
    ContinuedUP.green_quotient,full_kernel_W_parity hσ hd]
  ring

theorem full_kernel_numerator_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => fullKernelNumerator σ s X Y)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (8*fullKernelZResidue X Y)) := by
  have hs : Tendsto (fun s : ℂ => 4-s) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 8) := by
    convert ((tendsto_const_nhds (x:=(4:ℂ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun s : ℂ => 4-s) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 ((4:ℂ)-(-4)))) using 1 <;> norm_num
  apply (hs.mul (full_kernel_polar_green_residue hσ X Y)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hds
  rw [full_kernel_numerator_identity hσ hds]
  ring

/-- Pointwise finite-part representation in the ACTUAL numerator's first
frequency difference quotient. It requires no unproved derivative limit. -/
theorem full_kernel_finite_part_identity {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) (X Y : ℝ) :
    ContinuedUP.green .polar 2 (by norm_num) σ s X Y-fullKernelZResidue X Y/(s+4) =
      ((fullKernelNumerator σ s X Y-8*fullKernelZResidue X Y)/(s+4))/(4-s)+
        fullKernelZResidue X Y/(4-s) := by
  have hp : (4:ℂ)-s ≠ 0 := exterior_parity_strict_factor hd 4
  have hm : s+4 ≠ 0 := by
    intro he
    have hh : s = -4 := by linear_combination he
    subst s; norm_num [rayDampingDomain,damping,speed,Complex.mul_re] at hd
  rw [full_kernel_numerator_identity hσ hd]
  field_simp [hp,hm]
  <;> ring

/-- Conditional actual finite-part limit. The explicit hypothesis IS the
missing actual one-sided frequency derivative; no claim discharges it here.
In s normalization the denominator curvature contributes +R/8. -/
theorem full_kernel_finite_part_of_actual_derivative {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (X Y : ℝ) (d : ℂ)
    (hderiv : Tendsto (fun s => (fullKernelNumerator σ s X Y-8*fullKernelZResidue X Y)/(s+4))
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 d)) :
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) σ s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[rayDampingDomain σ] (-4:ℂ))
      (𝓝 (d/8+fullKernelZResidue X Y/8)) := by
  have hs : Tendsto (fun s : ℂ => 4-s) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 8) := by
    convert ((tendsto_const_nhds (x:=(4:ℂ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun s : ℂ => 4-s) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 ((4:ℂ)-(-4)))) using 1 <;> norm_num
  have ht := (hderiv.div hs (by norm_num : (8:ℂ) ≠ 0)).add
    ((tendsto_const_nhds (x:=fullKernelZResidue X Y)).div hs (by norm_num : (8:ℂ) ≠ 0))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hds
  exact (full_kernel_finite_part_identity hσ hds X Y).symm

/-- Same representation in the standard actual bank derivative language.
This is conditional: the actual HasDerivWithinAt input is still OPEN. -/
theorem full_kernel_finite_part_of_bank_derivative {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (X Y : ℝ) (d : ℂ)
    (hd : HasDerivWithinAt (fun s => fullKernelNumerator σ s X Y) d
      (rayDampingDomain σ) (-4)) :
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) σ s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[rayDampingDomain σ] (-4:ℂ))
      (𝓝 (d/8+fullKernelZResidue X Y/8)) := by
  apply full_kernel_finite_part_of_actual_derivative hσ X Y d
  have hn : (-4:ℂ) ∉ rayDampingDomain σ := by
    norm_num [rayDampingDomain,damping,speed,Complex.mul_re]
  have hh := (hasDerivWithinAt_iff_tendsto_slope' hn).mp hd
  simpa only [slope_fun_def_field,full_kernel_numerator_center,sub_neg_eq_add] using hh

/-- Equal residues cancel in a bank finite-part difference; distinctness
still requires dR!=dL from the actual bank derivative data. -/
theorem full_kernel_finite_part_difference (X Y : ℝ) (dR dL : ℂ) :
    (dR/8+fullKernelZResidue X Y/8)-(dL/8+fullKernelZResidue X Y/8) = (dR-dL)/8 := by ring

end RWZ
#print axioms RWZ.full_kernel_finite_part_of_actual_derivative
