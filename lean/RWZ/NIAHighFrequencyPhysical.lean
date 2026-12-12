import RWZ.NIAHighFrequencyJump
import RWZ.NIAHighFrequencyIntegralConsumer

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- The actual full NIA density is the jump of the TWO actual lateral
Green germs at EVERY high real frequency, including the horizon lattice.
No nonresonance, desired matching or denominator hypothesis remains. -/
theorem actual_rw_regular_density_physical (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 : ℝ, 0<ν0 ∧ ∀ ν : ℝ, ν0≤ν → ∀ X Y : ℝ,
      Tendsto (fun j =>
        (ContinuedUP.green .axial ell hell 1 (strictApproach 1 (-(ν:ℂ)) j) X Y-
          ContinuedUP.green .axial ell hell (-1) (strictApproach (-1) (-(ν:ℂ)) j) X Y)/
            (2*(Real.pi:ℂ)*Complex.I)) atTop
        (𝓝 (regularDensity .axial ell hell 1 ν ν X Y)) := by
  obtain ⟨νa,C,hνa,hC,ha⟩ := actual_rw_denominator ell hell
  obtain ⟨νg,hνg,hg⟩ := actual_rw_high_bank_germs ell hell
  let ν0 := max νa (max νg (PhysicalIncidenceProjector.threshold .axial ell 1))
  refine ⟨ν0,lt_of_lt_of_le hνa (le_max_left _ _),?_⟩
  intro ν hν X Y
  have hνa' : νa≤ν := (le_max_left _ _).trans hν
  have hνg' : νg≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνj : PhysicalIncidenceProjector.threshold .axial ell 1≤ν :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hνp : 0<ν := hνa.trans_le hνa'
  have har := (ha ν hνa').2.2
  have hal : PhysicalIncidenceProjector.hatA .axial ell hell 1 ν (-1) (-(ν:ℂ))≠0 := by
    intro hz
    have he := actual_rw_banks_norm_equal ell hell (by norm_num : (0:ℝ)<1) hνj
    rw [hz,norm_zero] at he
    exact (norm_ne_zero_iff.mpr har) he.symm
  have hj := regular_density_germ_jump .axial ell hell (by norm_num) hνj hνp
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1)) har hal X Y
  rw [hj]
  exact ((hg ν hνg' 1 (Or.inl rfl) X Y).sub
    (hg ν hνg' (-1) (Or.inr rfl) X Y)).div_const _

end RWZ.NIAHighFrequency
