import RWZ.RightDirectArcFront

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

theorem right_direct_arc_control_banks :
    rightDirectArcBank 1 = 1 ∧ rightDirectArcBank (-1) = -1 ∧ rightDirectArcBank Complex.I = 1 := by
  norm_num [rightDirectArcBank]

theorem right_direct_arc_control_wrong_bank : ¬0 ≤ (damping (-Complex.I*(-1)) 1).re := by
  norm_num [damping,speed]

theorem right_direct_arc_control_source (p : Parity) :
    RightJost.basisW p 2 (rightDirectArcBank 1) (-Complex.I*1) 1 = 2*Complex.I := by
  simpa using right_direct_arc_actual_wronskian p 2 (by omega) 1 (by norm_num) 1 (by norm_num)

theorem right_direct_arc_control_free_tangents (s : ℂ) (hs : s ≠ 0) :
    (1/(-2*s))*(-s) = (1/2:ℂ) ∧ (1/(-2*s))*s = -(1/2:ℂ) := by
  constructor <;> field_simp <;> ring

/-- An arbitrary finite reassignment at the bank cut cannot change the
front integral. No equality between the two boundary-bank values is used. -/
theorem right_direct_arc_control_cut_spike (a : ℂ) :
    (∫ θ in (0:ℝ)..Real.pi, Function.update (fun _ => (1/2:ℂ)) (Real.pi/2) a θ) = (Real.pi/2:ℂ) := by
  rw [right_direct_arc_cut_assignment]
  simp [Complex.real_smul]
  ring

theorem right_direct_arc_control_distance : |(2:ℝ)-5| = 3 ∧ |(2:ℝ)|+|5| = 7 := by norm_num

theorem right_direct_arc_control_product (a b : ℂ) :
    a*b-1 = (a-1)*b+(b-1) := by ring

theorem right_direct_arc_control_wrong_lower_front (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ¬Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell (-1) j |X-Y| X Y θ)
      atTop (𝓝 (Real.pi/2:ℂ)) := by
  intro ht
  have he := tendsto_nhds_unique (right_direct_arc_lower_front p ell hell X Y hX hY) ht
  have hr := congrArg Complex.re he
  simp only [Complex.neg_re,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im] at hr
  norm_num at hr
  linarith [pi_pos]

end RWZ
