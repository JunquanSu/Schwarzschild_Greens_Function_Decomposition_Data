import RWZ.QNMPairedSurvivorBasic

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem height_lt_half : height<(1/2:ℝ) := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  unfold height
  apply (div_lt_iff₀ (by positivity : 0<4*Real.pi)).mpr
  nlinarith [Real.pi_gt_three]

/-- No integer winding conversion is needed to rule out cancellation of
this next coefficient. Natural counts are cast to real before subtraction. -/
theorem imaginaryFactor_nonzero {m : ℕ} (hm : m≤2) {delta : ℝ}
    (hd : delta<0) (hs : Real.sin (height*delta)=0) : imaginaryFactor m delta≠0 := by
  have hh : 0<height := lt_trans (by norm_num) height_clearance
  have hc : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases hc with rfl|rfl|rfl
  · intro hz
    have he : delta= -(2*Real.pi) := by dsimp [imaginaryFactor] at hz; norm_num at hz; linarith
    have hp : 0<Real.sin (2*Real.pi*height) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by nlinarith [height_lt_half,Real.pi_pos])
    rw [he,show height* -(2*Real.pi)= -(2*Real.pi*height) by ring,Real.sin_neg] at hs
    linarith
  · intro hz
    have he : delta= -Real.pi := by dsimp [imaginaryFactor] at hz; norm_num at hz; linarith
    have hp : 0<Real.sin (Real.pi*height) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by nlinarith [height_lt_half,Real.pi_pos])
    rw [he,mul_neg,Real.sin_neg,mul_comm height Real.pi] at hs
    linarith
  · simpa only [imaginaryFactor,Nat.cast_ofNat,sub_self,zero_mul,zero_add] using ne_of_lt hd

theorem cos_abs_at_phase_zero {delta : ℝ} (hs : Real.sin (height*delta)=0) :
    |Real.cos (height*delta)|=1 := by
  have h := Real.sin_sq_add_cos_sq (height*delta)
  rw [hs] at h
  have ha := sq_abs (Real.cos (height*delta))
  nlinarith [abs_nonneg (Real.cos (height*delta))]

theorem phase_exp_at_zero {delta : ℝ} (hs : Real.sin (height*delta)=0) :
    Complex.exp (-Complex.I*(height:ℂ)*(delta:ℂ))=(Real.cos (height*delta):ℂ) := by
  have he : -Complex.I*(height:ℂ)*(delta:ℂ)=((-(height*delta):ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [he,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Real.cos_neg,Real.sin_neg,hs,neg_zero,Complex.ofReal_zero,mul_zero,zero_mul,add_zero]

theorem imaginary_product_pair (t A B : ℝ) :
    (Complex.I*(t:ℂ))*((A:ℂ)-Complex.I*(B:ℂ))+
      conj ((Complex.I*(t:ℂ))*((A:ℂ)-Complex.I*(B:ℂ)))=((2*t*B:ℝ):ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im];ring
  · simp [Complex.mul_re,Complex.mul_im]

noncomputable def firstPairCoefficient (ell n : ℕ) (X Y T : ℝ) : ℂ :=
  (beta ell:ℂ)*
    (PhysicalQNMPaired.allLeadingMode n X Y T*coefficient (negCount X Y) (T-(|X|+|Y|))+
      conj (PhysicalQNMPaired.allLeadingMode n X Y T*coefficient (negCount X Y) (T-(|X|+|Y|))))

/-- The concrete phase-zero coefficient is a nonzero real number. Its
norm has a uniform positive lower bound over the actual overtone label. -/
theorem firstPairCoefficient_lower (ell : ℕ) (hell : 2≤ell) (n : ℕ) {X Y T : ℝ}
    (hearly : T < |X|+|Y|) (hs : Real.sin (height*(T-(|X|+|Y|)))=0) :
    0<2*beta ell*PhysicalQNMPaired.phaseScale*|imaginaryFactor (negCount X Y) (T-(|X|+|Y|))| ∧
      2*beta ell*PhysicalQNMPaired.phaseScale*|imaginaryFactor (negCount X Y) (T-(|X|+|Y|))|≤
        ‖firstPairCoefficient ell n X Y T‖ := by
  let delta := T-(|X|+|Y|)
  let rho := PhysicalQNMPaired.geometryWeight n X Y
  let t := rho*Real.cos (height*delta)*(-1:ℝ)^n*PhysicalQNMPaired.phaseScale
  have hb := beta_pos ell hell
  have hk := PhysicalQNMPaired.phaseScale_pos
  have hB := imaginaryFactor_nonzero (negCount_le_two X Y) (by linarith) hs
  have hl : PhysicalQNMPaired.allLeadingMode n X Y T=Complex.I*(t:ℂ) := by
    rw [PhysicalQNMPaired.allLeadingMode,PhysicalQNMPaired.leadingMode,phase_exp_at_zero hs,
      PhysicalQNMPaired.center_leading_amplitude]
    dsimp [t,rho,delta]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  have ht : |t| = |rho| * PhysicalQNMPaired.phaseScale := by
    dsimp [t]
    rw [abs_mul,abs_mul,abs_mul,cos_abs_at_phase_zero hs,abs_pow,abs_neg,abs_one,one_pow,
      abs_of_pos hk]
    ring
  have he : firstPairCoefficient ell n X Y T=
      ((beta ell*(2*t*imaginaryFactor (negCount X Y) delta):ℝ):ℂ) := by
    rw [firstPairCoefficient,hl]
    change (beta ell:ℂ)*((Complex.I*(t:ℂ))*
      ((((1-2*(negCount X Y:ℝ))*Real.pi+delta:ℝ):ℂ)-
        Complex.I*(imaginaryFactor (negCount X Y) delta:ℂ))+
      conj ((Complex.I*(t:ℂ))*
        ((((1-2*(negCount X Y:ℝ))*Real.pi+delta:ℝ):ℂ)-
          Complex.I*(imaginaryFactor (negCount X Y) delta:ℂ)))) = _
    rw [imaginary_product_pair]
    push_cast
    rfl
  refine ⟨by exact mul_pos (mul_pos (mul_pos (by norm_num) hb) hk) (abs_pos.mpr hB),?_⟩
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
    abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ)<2),ht]
  have hr := PhysicalQNMPaired.geometry_weight_abs_lower n X Y
  change 1≤|rho| at hr
  nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0≤2*beta ell*PhysicalQNMPaired.phaseScale*|imaginaryFactor (negCount X Y) delta|)]

end RWZ.QNMPairedSurvivor
