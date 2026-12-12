import RWZ.QNMResidueAllPositionsDisk

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def centerTarget (n : ℕ) (X : ℝ) : RadialState := target (PhysicalQNM.center n) X
noncomputable def leading (n : ℕ) (X Y : ℝ) : ℂ :=
  -centerLeading n*(centerTarget n X).1*(centerTarget n Y).1

theorem mu_neg_inverse (s : ℂ) : (PhysicalIncidenceN1.mu (-s))⁻¹=PhysicalIncidenceN1.mu s := by
  simp only [PhysicalIncidenceN1.mu,horizonFloquetMultiplier,mul_neg,←Complex.exp_neg,neg_neg]

theorem left_mode_bound {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) :
    ‖leftMode s‖≤PhysicalIncidenceN1.muBound a := by
  rw [left_mode_dictionary,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
  exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (PhysicalIncidenceN1.mu_norm_bounds hs).1 (PhysicalIncidenceN1.mu_norm_bounds hs).2))
    (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

/-- Quantitative error of the EXPLICIT entire model, proved from exact
exponential differences, never by differentiating an O estimate. -/
theorem left_mode_displacement {s c : ℂ} {F : ℝ}
    (harg : ‖-2*(Real.pi:ℂ)*Complex.I*(s-c)‖≤1)
    (hm : ‖PhysicalIncidenceN1.mu c‖≤F) (hi : ‖(PhysicalIncidenceN1.mu c)⁻¹‖≤F) :
    ‖leftMode s-leftMode c‖≤4*Real.pi*F*‖s-c‖ := by
  have hF : 0≤F := (norm_nonneg _).trans hm
  have he := inverse_mu_displacement s c harg
  have hnarg : ‖-2*(Real.pi:ℂ)*Complex.I*((-s)-(-c))‖≤1 := by
    convert harg using 1
    rw [show -2*(Real.pi:ℂ)*Complex.I*((-s)-(-c))=
      -(-2*(Real.pi:ℂ)*Complex.I*(s-c)) by ring,norm_neg]
  have hp := inverse_mu_displacement (-s) (-c) hnarg
  rw [mu_neg_inverse,mu_neg_inverse,show -s-(-c)=-(s-c) by ring,norm_neg] at hp
  have hc1 : ‖PhysicalIncidenceN1.mu s-PhysicalIncidenceN1.mu c‖≤F*4*Real.pi*‖s-c‖ :=
    hp.trans (by gcongr)
  have hc2 : ‖(PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹‖≤F*4*Real.pi*‖s-c‖ :=
    he.trans (by gcongr)
  rw [left_mode_dictionary,left_mode_dictionary,
    show (PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)/(2*Complex.I)-
      (PhysicalIncidenceN1.mu c-(PhysicalIncidenceN1.mu c)⁻¹)/(2*Complex.I)=
      ((PhysicalIncidenceN1.mu s-PhysicalIncidenceN1.mu c)-
        ((PhysicalIncidenceN1.mu s)⁻¹-(PhysicalIncidenceN1.mu c)⁻¹))/(2*Complex.I) by ring,
    norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
  exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hc1 hc2))
    (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

theorem center_inverse_square (n : ℕ) : (PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹^2=-(1/3:ℂ) := by
  have h := PhysicalQNM.model_floquet (PhysicalQNM.center n)
  rw [PhysicalQNM.model_center] at h
  change 0=1+3*(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹^2 at h
  linear_combination -(1/3:ℂ)*h

theorem center_mu_square (n : ℕ) : (PhysicalIncidenceN1.mu (PhysicalQNM.center n))^2=-(3:ℂ) := by
  have hi : (1:ℂ)/(PhysicalIncidenceN1.mu (PhysicalQNM.center n))^2=-(1/3:ℂ) := by
    simpa only [one_div,inv_pow] using center_inverse_square n
  have he := (div_eq_iff (pow_ne_zero 2 (PhysicalIncidenceN1.mu_nonzero _))).mp hi
  linear_combination (3:ℂ)*he

theorem center_left_mode (n : ℕ) :
    leftMode (PhysicalQNM.center n)=(-2*Complex.I/3)*PhysicalIncidenceN1.mu (PhysicalQNM.center n) := by
  unfold leftMode
  rw [beta_dictionary]
  change (1-(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹^2)/
    (2*Complex.I/PhysicalIncidenceN1.mu (PhysicalQNM.center n))=_
  rw [center_inverse_square]
  field_simp [PhysicalIncidenceN1.mu_nonzero _,Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

theorem center_left_square (n : ℕ) : (leftMode (PhysicalQNM.center n))^2=(4/3:ℂ) := by
  rw [center_left_mode,mul_pow,center_mu_square]
  ring_nf
  norm_num [Complex.I_sq]

theorem leading_positive (n : ℕ) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    leading n X Y=1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)) := by
  simp only [leading,centerTarget,target,if_pos hX,if_pos hY,Prod.fst,mul_one,centerLeading,neg_div,neg_neg]

theorem leading_negative (n : ℕ) {X Y : ℝ} (hX : X<0) (hY : Y<0) :
    leading n X Y=1/(3*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)) := by
  simp only [leading,centerTarget,target,if_neg (not_lt.mpr hX.le),if_neg (not_lt.mpr hY.le),Prod.fst]
  rw [show -centerLeading n*leftMode (PhysicalQNM.center n)*leftMode (PhysicalQNM.center n)=
    -centerLeading n*(leftMode (PhysicalQNM.center n))^2 by ring,center_left_square]
  unfold centerLeading
  field_simp
  ring

theorem leading_cross (n : ℕ) {X Y : ℝ} (hX : X<0) (hY : 0<Y) :
    leading n X Y= -Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)) := by
  simp only [leading,centerTarget,target,if_neg (not_lt.mpr hX.le),if_pos hY,Prod.fst,mul_one]
  rw [center_left_mode]
  unfold centerLeading
  field_simp [PhysicalIncidenceN1.mu_nonzero _,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne']
  ring_nf
  field_simp [PhysicalIncidenceN1.mu_nonzero _,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne']
  ring

theorem leading_reciprocal (n : ℕ) (X Y : ℝ) : leading n X Y=leading n Y X := by
  unfold leading
  ring

end RWZ.QNMResidueAllPositions
