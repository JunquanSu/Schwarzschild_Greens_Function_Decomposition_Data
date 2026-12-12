import RWZ.NIAHighFrequencyBothContinuity

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- The actual conjugacy of the SAME selected horizon/full-UP W proves
the other bank nonzero. This is valid for BOTH physical parities; it does
not copy the RW opposite-bank model into Z. -/
theorem other_hatted_bank_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hν : 0<ν) (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a)
    (hp : PhysicalIncidenceProjector.hatA p ell hell a R 1 (-(ν:ℂ))≠0) :
    PhysicalIncidenceProjector.hatA p ell hell a R (-1) (-(ν:ℂ))≠0 := by
  have hd (σ : ℝ) : 0≤(damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hs0 : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hwp : selectedW p ell hell R 1 0 (-(ν:ℂ))≠0 := by
    rw [selected_w_incidence p ell hell ha hR (Or.inl rfl) hs (hd 1)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (normalizing_phase_nonzero _)) hp
  have hwm : selectedW p ell hell R (-1) 0 (-(ν:ℂ))≠0 := by
    rw [selected_w_real_conjugate p ell hell ha hR hν hs]
    intro he
    apply hwp
    have hh := congrArg conj he
    simpa only [Complex.conj_conj,map_zero] using hh
  intro hm
  apply hwm
  rw [selected_w_incidence p ell hell ha hR (Or.inr rfl) hs (hd (-1)),hm,mul_zero]

/-- Actual BOTH-bank NIA density identity at EVERY high real frequency,
lattice included, for RW AND Z. No raw normalization-pole values appear. -/
theorem actual_regular_density_physical (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 : ℝ, 0<ν0 ∧ ∀ ν : ℝ, ν0≤ν → ∀ X Y : ℝ,
      Tendsto (fun j =>
        (ContinuedUP.green p ell hell 1 (strictApproach 1 (-(ν:ℂ)) j) X Y-
          ContinuedUP.green p ell hell (-1) (strictApproach (-1) (-(ν:ℂ)) j) X Y)/
            (2*(Real.pi:ℂ)*Complex.I)) atTop
        (𝓝 (regularDensity p ell hell 1 ν ν X Y)) := by
  obtain ⟨νa,C,hνa,hC,hb⟩ := actual_denominator p ell hell
  let ν0 := max νa (PhysicalIncidenceProjector.threshold p ell 1)
  refine ⟨ν0,hνa.trans_le (le_max_left _ _),?_⟩
  intro ν hν X Y
  have hνa' : νa≤ν := (le_max_left _ _).trans hν
  have hνj : PhysicalIncidenceProjector.threshold p ell 1≤ν := (le_max_right _ _).trans hν
  have hνp : 0<ν := hνa.trans_le hνa'
  have hs := mem_closedBall_self (by norm_num : (0:ℝ)≤1) (x:= -(ν:ℂ))
  have hp := (hb ν hνa').2.2
  have hm := other_hatted_bank_nonzero p ell hell (by norm_num) hνj hνp hs hp
  have hj := regular_density_germ_jump p ell hell (by norm_num) hνj hνp hs hp hm X Y
  rw [hj]
  exact ((regular_bank_green_lateral p ell hell (by norm_num) hνj (Or.inl rfl) hp X Y).sub
    (regular_bank_green_lateral p ell hell (by norm_num) hνj (Or.inr rfl) hm X Y)).div_const _

end RWZ.NIAHighFrequency
