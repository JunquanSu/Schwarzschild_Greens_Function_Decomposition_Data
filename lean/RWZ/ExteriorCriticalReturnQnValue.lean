import RWZ.ExteriorCriticalReturnQnAlgebra

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology ComplexConjugate

theorem qn_wave_reconstruction (z u p : ℂ) :
    u = Complex.exp (-z)*(Complex.exp z*(u+p)/2)+
      Complex.exp z*(Complex.exp (-z)*(u-p)/2) := by
  have he : Complex.exp (-z)*Complex.exp z=1 := by
    rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  have hf : Complex.exp z*Complex.exp (-z)=1 := by rw [mul_comm]; exact he
  linear_combination -((u+p)/2)*he-((u-p)/2)*hf

theorem qn_collar_reconstruction (ell : ℕ) (a R B : ℝ) (s : ℂ) :
    (ExteriorCollar.collarFamily .axial ell a R B 1 s).1 =
      Complex.exp (-s*((1/R:ℝ):ℂ))*outgoingPlane ell a R B s+
      Complex.exp (s*((1/R:ℝ):ℂ))*incomingPlane ell a R B s := by
  have he := qn_wave_reconstruction (s*((1/R:ℝ):ℂ))
    (ExteriorCollar.collarFamily .axial ell a R B 1 s).1
    (ExteriorCollar.collarFamily .axial ell a R B 1 s).2
  simpa only [outgoingPlane,incomingPlane,neg_mul] using he

/-- Actual selected sigma+ NIA bank at its real collar, uniformly for ALL
large real nu, including every horizon lattice. No resonance deletion. -/
theorem qn_actual_down_value (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ ν0 C : ℝ, 0 < ν0 ∧ 0 < C ∧ ∀ ν : ℝ, ν0 ≤ ν →
      ‖RightJost.value .axial ell 1 (-(ν:ℂ)) (1/ν)-qnModelValue ν‖ ≤ C/sqrt ν := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := return_actual_plane_rates ell hell ha hB
  refine ⟨max R0 (8*(a+1)),(Real.exp 1+Real.exp (-1))*C,
    lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro ν hν
  have hνp : 0 < ν := hR0.trans_le ((le_max_left _ _).trans hν)
  have h8 : 8*(a+1) ≤ ν := (le_max_right _ _).trans hν
  have hν0 : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνp.ne'
  have hdn : 0 ≤ (ExteriorJost.damping (-(ν:ℂ)) 1).re := by
    simpa only [Complex.ofReal_neg] using
      (show 0 ≤ (ExteriorJost.damping ((-ν:ℝ):ℂ) 1).re by rw [RightJost.real_parameter_damping])
  have hDisk : ‖-(ν:ℂ)+(ν:ℂ)‖ ≤ a := by simpa using ha.le
  have hc := hb ν ((le_max_left _ _).trans hν) (-(ν:ℂ)) hDisk
  have hcol := ExteriorCollar.collar_family_physical_bank .axial ell hell ha h8
    (lt_of_le_of_lt (le_max_left _ _) hB) (Or.inl rfl)
    (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hDisk) hdn
  have hright := cut_reality_right_ray_state .axial ell hell (Or.inl rfl)
    (neg_ne_zero.mpr hν0) hdn (one_div_pos.mpr hνp)
  have hv : RightJost.value .axial ell 1 (-(ν:ℂ)) (1/ν) =
      (ExteriorCollar.collarFamily .axial ell a ν B 1 (-(ν:ℂ))).1 := by
    exact hright.1.trans (congrArg Prod.fst hcol).symm
  have hz : (-(ν:ℂ))*((1/ν:ℝ):ℂ) = -1 := by push_cast; field_simp
  have hphase : -(2*(-(ν:ℂ))*(Complex.I*(Real.pi:ℂ))) =
      2*(Real.pi:ℂ)*Complex.I*(ν:ℂ) := by ring
  rw [hphase] at hc
  have hre := qn_collar_reconstruction ell a ν B (-(ν:ℂ))
  have hzn : -(-(ν:ℂ))*((1/ν:ℝ):ℂ)=1 := by
    have he := congrArg Neg.neg hz
    simpa only [neg_mul,neg_neg] using he
  rw [hzn,hz] at hre
  have hid : RightJost.value .axial ell 1 (-(ν:ℂ)) (1/ν)-qnModelValue ν =
      Complex.exp 1*(outgoingPlane ell a ν B (-(ν:ℂ))-1)+
      Complex.exp (-1)*(incomingPlane ell a ν B (-(ν:ℂ))-
        2*Complex.I*Complex.exp (2*(Real.pi:ℂ)*Complex.I*(ν:ℂ))) := by
    rw [hv,hre]
    unfold qnModelValue
    ring
  rw [hid]
  calc
    _ ≤ ‖Complex.exp 1*(outgoingPlane ell a ν B (-(ν:ℂ))-1)‖+
        ‖Complex.exp (-1)*(incomingPlane ell a ν B (-(ν:ℂ))-
          2*Complex.I*Complex.exp (2*(Real.pi:ℂ)*Complex.I*(ν:ℂ)))‖ := norm_add_le _ _
    _ ≤ Real.exp 1*(C/sqrt ν)+Real.exp (-1)*(C/sqrt ν) := by
      rw [norm_mul,norm_mul]
      have hp : ‖Complex.exp (1:ℂ)‖=Real.exp 1 := by rw [Complex.norm_exp]; norm_num
      have hm : ‖Complex.exp (-1:ℂ)‖=Real.exp (-1) := by rw [Complex.norm_exp]; norm_num
      rw [hp,hm]
      exact add_le_add (mul_le_mul_of_nonneg_left hc.1 (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hc.2 (Real.exp_pos _).le)
    _ = _ := by ring

end RWZ.ExteriorCriticalReturn
