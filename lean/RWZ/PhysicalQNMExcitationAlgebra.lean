import RWZ.PhysicalQNMExcitationIdentity

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- Quantitative quotient instrument. Physical bounds are discharged by
the actual root/N1/hatB theorems in the final consumer. -/
theorem quotient_error {B b D d : ℂ} {EB ED M : ℝ}
    (hD : 1 ≤ ‖D‖) (hd : 1 ≤ ‖d‖) (hB : ‖B-b‖ ≤ EB) (heD : ‖D-d‖ ≤ ED) (hb : ‖b‖ ≤ M) :
    ‖B/D-b/d‖ ≤ EB+M*ED := by
  have hD0 : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM : 0 ≤ M := (norm_nonneg b).trans hb
  have hED : 0 ≤ ED := (norm_nonneg (D-d)).trans heD
  have hprod : 1 ≤ ‖D*d‖ := by rw [norm_mul]; nlinarith
  have hid : B/D-b/d = (B-b)/D+b*(d-D)/(D*d) := by field_simp [hD0,hd0]; ring
  rw [hid]
  calc
    _ ≤ ‖(B-b)/D‖+‖b*(d-D)/(D*d)‖ := norm_add_le _ _
    _ ≤ ‖B-b‖+‖b*(d-D)‖ := by
      rw [norm_div,norm_div]
      exact add_le_add (div_le_self (norm_nonneg _) hD) (div_le_self (norm_nonneg _) hprod)
    _ ≤ EB+M*ED := by
      rw [norm_mul,norm_sub_rev d D]
      exact add_le_add hB (mul_le_mul hb heD (norm_nonneg _) hM)

theorem leading_quotient (s : ℂ) :
    (2*Complex.I/PhysicalIncidenceN1.mu s)/(4*(Real.pi:ℂ)*Complex.I)/(2*s) =
      1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu s*s) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [hp,Complex.I_ne_zero,PhysicalIncidenceN1.mu_nonzero s,hs]
    ring_nf
    field_simp [hp,Complex.I_ne_zero,PhysicalIncidenceN1.mu_nonzero s,hs]
    ring_nf
    simp [Complex.I_sq]

theorem hatted_excitation_error (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    {CB CD : ℝ} (hR : 0 < R) (hCB : 0 ≤ CB) (hCD : 0 ≤ CD)
    (hs : ‖s+(R:ℂ)‖ ≤ a) (hn : R/2 ≤ ‖s‖)
    (hd : 1 ≤ ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s‖)
    (hB : ‖hatB ell hell R s-2*Complex.I/PhysicalIncidenceN1.mu s‖ ≤ CB/Real.sqrt R)
    (hder : ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s-4*(Real.pi:ℂ)*Complex.I‖ ≤ CD/Real.sqrt R) :
    ‖hattedExcitation ell hell a R s-1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu s*s)‖ ≤
      (CB+PhysicalIncidenceN1.uBound a*CD)/(R*Real.sqrt R) := by
  have hmodel : 1 ≤ ‖4*(Real.pi:ℂ)*Complex.I‖ := by
    rw [PhysicalQNM.model_derivative_norm]
    linarith [Real.pi_gt_three]
  have hb : ‖2*Complex.I/PhysicalIncidenceN1.mu s‖ ≤ PhysicalIncidenceN1.uBound a :=
    (norm_fst_le (PhysicalIncidenceN1.uModel s)).trans (PhysicalIncidenceN1.model_bounds hs).2
  have he := quotient_error hd hmodel hB hder hb
  rw [←leading_quotient s]
  have hid : hattedExcitation ell hell a R s-
      (2*Complex.I/PhysicalIncidenceN1.mu s)/(4*(Real.pi:ℂ)*Complex.I)/(2*s) =
      (hatB ell hell R s/deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s-
        (2*Complex.I/PhysicalIncidenceN1.mu s)/(4*(Real.pi:ℂ)*Complex.I))/(2*s) := by
    simp only [hattedExcitation,div_eq_mul_inv,mul_inv_rev,sub_mul]
    ring
  rw [hid,norm_div,norm_mul,Complex.norm_ofNat]
  have hden : R ≤ 2*‖s‖ := by linarith
  have hsum : 0 ≤ CB/Real.sqrt R+PhysicalIncidenceN1.uBound a*(CD/Real.sqrt R) := by
    have hM : 0 ≤ PhysicalIncidenceN1.uBound a := by
      dsimp [PhysicalIncidenceN1.uBound,PhysicalIncidenceN1.muBound]; positivity
    positivity
  exact ((div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*‖s‖)).trans
    (div_le_div_of_nonneg_left hsum hR hden)).trans_eq (by ring)

end RWZ.PhysicalQNMExcitation
