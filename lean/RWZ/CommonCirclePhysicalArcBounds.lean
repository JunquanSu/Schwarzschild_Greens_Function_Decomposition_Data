import RWZ.CommonCirclePhysicalArcParameter

namespace RWZ
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

theorem full_lower_k_im (n : ℕ) (θ : ℝ) :
    (rightDirectArcK (-1) n θ).im= -goodRadius n*Real.sin θ := by
  simp [rightDirectArcK,Complex.mul_im,Complex.mul_re,Complex.exp_im,Real.sin_neg]

theorem full_lower_k_norm (n : ℕ) (θ : ℝ) : ‖rightDirectArcK (-1) n θ‖=goodRadius n := by
  have h := right_direct_arc_s_norm (-1) n θ
  simpa only [rightDirectArcS,norm_mul,norm_neg,Complex.norm_I,one_mul] using h

theorem full_lower_density_integrable_of_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y : ℝ)
    (hw : ∀ (σ : ℝ), (σ=1 ∨ σ= -1) → ∀ θ∈Icc (0:ℝ) Real.pi,
      0≤(damping (rightDirectArcS (-1) n θ) σ).re →
      ContinuedUP.fullW p ell hell σ (rightDirectArcS (-1) n θ)≠0) :
    IntervalIntegrable (fullLowerDensity p ell hell n T X Y) volume 0 Real.pi := by
  have hη : (-1:ℝ)=1 ∨ (-1:ℝ)= -1 := Or.inr rfl
  have hd := right_direct_arc_half_damping hη n
  have h0c : (0:ℝ)≤Real.pi/2 := by positivity
  have hcπ : Real.pi/2≤Real.pi := by linarith [pi_pos]
  have hc0 := full_lower_branch_continuous p ell hell 1 (Or.inl rfl) n T X Y
    (Icc 0 (Real.pi/2)) hd.1 (fun θ hθ=>hw 1 (Or.inl rfl) θ
      ⟨hθ.1,hθ.2.trans hcπ⟩ (hd.1 θ hθ))
  have hc1 := full_lower_branch_continuous p ell hell (-1) (Or.inr rfl) n T X Y
    (Icc (Real.pi/2) Real.pi) hd.2 (fun θ hθ=>hw (-1) (Or.inr rfl) θ
      ⟨h0c.trans hθ.1,hθ.2⟩ (hd.2 θ hθ))
  have hi0 : IntervalIntegrable (fullLowerDensity p ell hell n T X Y) volume 0 (Real.pi/2) := by
    apply (hc0.intervalIntegrable_of_Icc h0c).congr
    rw [uIoc_of_le h0c]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold fullLowerDensity
    rw [right_direct_arc_bank_left hη n ⟨hθ.1.le,hθ.2⟩]
  have hi1 : IntervalIntegrable (fullLowerDensity p ell hell n T X Y) volume (Real.pi/2) Real.pi := by
    apply (hc1.intervalIntegrable_of_Icc hcπ).congr
    rw [uIoc_of_le hcπ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold fullLowerDensity
    rw [right_direct_arc_bank_right hη n hθ]
  exact hi0.trans hi1

/-- Exact Fourier phase and contour Jacobian applied to the full actual
kernel bound. The hypotheses remain explicit in this reusable consumer. -/
theorem full_lower_density_envelope_of_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y C : ℝ) (_hC : 0≤C)
    (hb : ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) → k.im≤0 → 0≤σ*k.re →
      ‖k‖=goodRadius n →
      ‖ContinuedUP.green p ell hell σ (-Complex.I*k) X Y‖≤
        C/‖k‖*Real.exp (|k.im| * (|X|+|Y|))) :
    ∀ θ∈Icc (0:ℝ) Real.pi, ‖fullLowerDensity p ell hell n T X Y θ‖≤
      C*Real.exp (-((T-(|X|+|Y|))*goodRadius n)*Real.sin θ) := by
  intro θ hθ
  let k := rightDirectArcK (-1) n θ
  let s := rightDirectArcS (-1) n θ
  let σ := rightDirectArcBank k
  have hR : 0<goodRadius n := good_radius_positive n
  have hsn : ‖s‖=goodRadius n := right_direct_arc_s_norm (-1) n θ
  have hkn : ‖k‖=goodRadius n := full_lower_k_norm n θ
  have hsin : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have him : k.im≤0 := by dsimp [k];rw [full_lower_k_im];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) hsin
  have hr : s.re=k.im := by simp [s,rightDirectArcS,k,Complex.mul_re]
  have hσ := right_direct_arc_bank_direction k
  have hd : 0≤σ*k.re := by
    rw [←right_direct_arc_damping_re]
    exact right_direct_arc_bank_damping k
  have hg := hb σ k hσ him hd hkn
  have hn : ‖fullLowerDensity p ell hell n T X Y θ‖=
      Real.exp (s.re*T)*‖ContinuedUP.green p ell hell σ s X Y‖*‖s‖ := by
    simp only [fullLowerDensity,fullLowerBranchDensity,norm_mul,Complex.norm_exp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  rw [hn]
  have he : Real.exp (s.re*T)*(C/‖k‖*Real.exp (|k.im| * (|X|+|Y|)))*‖s‖=
      C*Real.exp (-((T-(|X|+|Y|))*goodRadius n)*Real.sin θ) := by
    rw [hr,hsn,hkn,abs_of_nonpos him]
    have hk : k.im= -goodRadius n*Real.sin θ := full_lower_k_im n θ
    rw [hk]
    calc
      _=C*(Real.exp ((-goodRadius n*Real.sin θ)*T)*
        Real.exp (-(-goodRadius n*Real.sin θ)*(|X|+|Y|))) := by field_simp;ring
      _=_ := by rw [←Real.exp_add];congr 2;ring
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) (norm_nonneg s)).trans_eq he

end RWZ
