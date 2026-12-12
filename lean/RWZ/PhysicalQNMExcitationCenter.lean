import RWZ.PhysicalQNMExcitationRate

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology

theorem inverse_mu_displacement (s c : ℂ)
    (hs : ‖-2*(Real.pi:ℂ)*Complex.I*(s-c)‖ ≤ 1) :
    ‖(PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹‖ ≤
      ‖(PhysicalIncidenceN1.mu c)⁻¹‖*4*Real.pi*‖s-c‖ := by
  have he : (PhysicalIncidenceN1.mu s)⁻¹ =
      (PhysicalIncidenceN1.mu c)⁻¹*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(s-c)) := by
    simp only [PhysicalIncidenceN1.mu,horizonFloquetMultiplier,←Complex.exp_neg]
    rw [←Complex.exp_add]
    congr 1
    ring
  rw [he,show (PhysicalIncidenceN1.mu c)⁻¹*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(s-c))-
    (PhysicalIncidenceN1.mu c)⁻¹ = (PhysicalIncidenceN1.mu c)⁻¹*
      (Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(s-c))-1) by ring,norm_mul]
  apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hs) (norm_nonneg _)).trans_eq
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

noncomputable def centerLeading (n : ℕ) : ℂ :=
  -1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ))

/-- Recenter the leading coefficient using quantitative phase and
frequency errors; the anchors remain fixed. -/
theorem leading_recenter {s c : ℂ} {a R D F : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hs : ‖s+(R:ℂ)‖ ≤ a) (hn : R/2 ≤ ‖s‖)
    (hmu : ‖(PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹‖ ≤ D/Real.sqrt R)
    (hc : ‖(PhysicalIncidenceN1.mu c)⁻¹‖ ≤ F) :
    ‖1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu s*s)+
      1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu c*(R:ℂ))‖ ≤
      (2*D+2*F*a)/(R*Real.sqrt R) := by
  have hRp : 0 < R := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hn)
  have hRc : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRp.ne'
  have hden : 0 < R/2 := by linarith
  have hid : 1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu s*s)+
      1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu c*(R:ℂ)) =
      (1/(4*(Real.pi:ℂ)))*
        (((PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹)/s+
          (PhysicalIncidenceN1.mu c)⁻¹*(s+(R:ℂ))/(s*(R:ℂ))) := by
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    linear_combination
      (-(1/4:ℂ)*(Real.pi:ℂ)⁻¹*(PhysicalIncidenceN1.mu c)⁻¹*(R:ℂ)⁻¹)*(mul_inv_cancel₀ hs0) +
      (-(1/4:ℂ)*(Real.pi:ℂ)⁻¹*(PhysicalIncidenceN1.mu c)⁻¹*s⁻¹)*(mul_inv_cancel₀ hRc)

  have hfour : ‖(1:ℂ)/(4*(Real.pi:ℂ))‖ ≤ 1 := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity : 0 < 4*Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hfirst : ‖((PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹)/s‖ ≤
      2*D/(R*Real.sqrt R) := by
    rw [norm_div]
    exact ((div_le_div_of_nonneg_right hmu (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hden hn)).trans_eq (by ring)
  have hsecond : ‖(PhysicalIncidenceN1.mu c)⁻¹*(s+(R:ℂ))/(s*(R:ℂ))‖ ≤
      2*F*a/(R*Real.sqrt R) := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRp]
    have hdn : R/2*R ≤ ‖s‖*R := mul_le_mul_of_nonneg_right hn hRp.le
    have hb := (div_le_div_of_nonneg_right (mul_le_mul hc hs (norm_nonneg _) hF) (by positivity : 0 ≤ ‖s‖*R)).trans
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ F*a) (by positivity : 0 < R/2*R) hdn)
    calc
      _ ≤ F*a/(R/2*R) := hb
      _ = (2*F*a/R)*(1/R) := by ring
      _ ≤ (2*F*a/R)*(1/Real.sqrt R) :=
        mul_le_mul_of_nonneg_left (PhysicalIncidenceN1.rate_control hR).2.2.1 (by positivity)
      _ = _ := by ring
  rw [hid,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hfour).trans
    (((norm_add_le _ _).trans (add_le_add hfirst hsecond)).trans_eq (by ring))

/-- Explicit center-based leading coefficient, not a formula depending on
an unknown perturbed root. R_n=n/2+1/4, c_n=-R_n-i log3/(4pi).
The complete actual excitation error is O(R_n^(-3/2)). -/
theorem actual_center_excitation_rate (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖excitation ell hell (sPole ell hell n)-centerLeading n‖ ≤
        C/(realCenter n*Real.sqrt (realCenter n)) := by
  obtain ⟨Ne,Ce,hCe,hE⟩ := actual_excitation_rate ell hell
  obtain ⟨Nr,Cr,hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let a := height+2
  let F := PhysicalIncidenceN1.muBound a
  let D := 2*F*Cr
  let C := Ce+2*D+2*F*a
  have hF : 0 < F := Real.exp_pos _
  have ha : 0 < a := width_pos
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max Ne (max Nr Nc),C,by dsimp [C]; positivity,?_⟩
  intro n hn
  have hne : Ne ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nc ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hf := hroot n hnr
  have hr1 := (hcut n hnc).2.2.1
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖ ≤ a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      ball_subset_closedBall (center_disk_interior n hf.mem_disk)
  have hcenter : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖ ≤ a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      ball_subset_closedBall (center_disk_interior n (mem_closedBall_self radius_pos.le))
  have harg : ‖-2*(Real.pi:ℂ)*Complex.I*(sPole ell hell n-PhysicalQNM.center n)‖ ≤ 1 := by
    rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hh : ‖sPole ell hell n-PhysicalQNM.center n‖ ≤ radius := by
      simpa only [mem_closedBall,dist_eq_norm] using hf.mem_disk
    calc
      _ ≤ 2*Real.pi*radius := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 1/32 := by unfold radius; field_simp; ring
      _ ≤ 1 := by norm_num
  have hmu : ‖(PhysicalIncidenceN1.mu (sPole ell hell n))⁻¹-(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹‖ ≤
      D/Real.sqrt (realCenter n) := by
    have hb := inverse_mu_displacement (sPole ell hell n) (PhysicalQNM.center n) harg
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_right (PhysicalIncidenceN1.mu_norm_bounds hcenter).2 (by positivity : 0 ≤ 4*Real.pi))
      hf.displacement (norm_nonneg _) (by positivity)
    calc
      _ ≤ ‖(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹‖*(4*Real.pi)*
          ‖sPole ell hell n-PhysicalQNM.center n‖ := by simpa only [mul_assoc] using hb
      _ ≤ F*(4*Real.pi)*(Cr/Real.sqrt (realCenter n)/(2*Real.pi)) := hh
      _ = D/Real.sqrt (realCenter n) := by dsimp [D]; field_simp; ring

  have hRo := PhysicalIncidenceN1.real_cutoff ell width_pos hf.projector_admitted
  have hnrm := (horizon_critical_outer_leg_disk width_pos.le hRo hs).2.1
  have hc := leading_recenter hr1 ha.le hD.le hF.le hs hnrm hmu (PhysicalIncidenceN1.mu_norm_bounds hcenter).2
  have he := (norm_sub_le_norm_sub_add_norm_sub (excitation ell hell (sPole ell hell n))
    (1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (sPole ell hell n)*sPole ell hell n)) (centerLeading n)).trans
    (add_le_add (hE n hne) (by simpa only [centerLeading,div_neg,neg_div,sub_neg_eq_add] using hc))
  exact he.trans_eq (by dsimp [C]; ring)

end RWZ.PhysicalQNMExcitation
