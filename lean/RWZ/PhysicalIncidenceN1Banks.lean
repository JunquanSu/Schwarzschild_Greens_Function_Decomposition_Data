import RWZ.PhysicalIncidenceN1Conjugate

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem upper_bank_conjugate (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hs : s ∈ closedBall (-(R:ℂ)) a) (hi : 0 < s.im) :
    PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1) s =
      conj (PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1 (conj s)) := by
  have hm : 0 < (ExteriorJost.damping s (-1)).re := by
    simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using hi
  have hp : 0 < (ExteriorJost.damping (conj s) 1).re := by
    simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using hi
  have hc := conjugate_disk hs
  have hs0 := (PhysicalIncidenceProjector.disk_domain .axial ell ha hR hc).2.2.2.1
  rw [PhysicalIncidenceProjector.bankHatA_ordinary_overlap .axial ell hell ha hR (Or.inr rfl) hs
      (full_kernel_bank_nonresonant hm) hm.le,
    PhysicalIncidenceProjector.bankHatA_ordinary_overlap .axial ell hell ha hR (Or.inl rfl) hc
      (full_kernel_bank_nonresonant hp) hp.le]
  have hi' := incidence_conjugate .axial ell hell hs0 hp.le
  have hf := bank_factor_conjugate (conj s)
  simp only [Complex.conj_conj] at hi' hf
  rw [hi',hf,map_mul]

/-- Genuine actual conjugacy, extended analytically from the physical
upper/lower bank overlap to the WHOLE disk, including the horizon lattice.
No raw assigned resonant value or guessed minus-bank model is used. -/
theorem whole_bank_conjugate (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R) :
    EqOn (PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1))
      (fun s => conj (PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1 (conj s)))
      (closedBall (-(R:ℂ)) a) := by
  have hm := PhysicalIncidenceProjector.bankHatA_analytic_disk .axial ell hell ha hR (σ:= -1) (Or.inr rfl)
  have hp := PhysicalIncidenceProjector.bankHatA_analytic_disk .axial ell hell ha hR (σ:=1) (Or.inl rfl)
  have hg : AnalyticOnNhd ℂ
      (fun s => conj (PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1 (conj s)))
      (closedBall (-(R:ℂ)) a) := fun s hs => reflected_analyticAt (hp _ (conjugate_disk hs))
  let z : ℂ := -(R:ℂ)+Complex.I*((a/2:ℝ):ℂ)
  have hz : z ∈ ball (-(R:ℂ)) a := by
    rw [mem_ball,dist_eq_norm]
    simp only [z,add_sub_cancel_left,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ha)]
    linarith
  have hzi : 0 < z.im := by dsimp [z]; simp; linarith
  have he : (PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1)) =ᶠ[𝓝 z]
      (fun s => conj (PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1 (conj s))) := by
    have hb : ∀ᶠ s in 𝓝 z, s ∈ ball (-(R:ℂ)) a := isOpen_ball.mem_nhds hz
    have hi : ∀ᶠ s : ℂ in 𝓝 z, 0 < s.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzi
    filter_upwards [hb,hi] with s hs hsi
    exact upper_bank_conjugate ell hell ha hR (ball_subset_closedBall hs) hsi
  exact hm.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall _ _).isPreconnected
    (ball_subset_closedBall hz) he

theorem multiplier_conjugate (s : ℂ) : conj (mu (conj s)) = (mu s)⁻¹ := by
  simp only [mu,horizonFloquetMultiplier]
  rw [←Complex.exp_conj,←Complex.exp_neg]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.conj_conj]
  ring

/-- Actual minus-bank rate derives from ACTUAL conjugacy. Its natural
regularizer is1-mu^2 and its leading term is1+3mu^2. -/
theorem actual_minus_error (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
      ‖PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1) s-(1+3*(mu s)^2)‖ ≤ C/Real.sqrt R := by
  obtain ⟨Rp,C,hRp,hC,hp⟩ := actual_plus_error ell hell ha
  refine ⟨max Rp (PhysicalIncidenceProjector.threshold .axial ell a),C,
    lt_of_lt_of_le hRp (le_max_left _ _),hC,?_⟩
  intro R hR s hs
  have hrp : Rp ≤ R := (le_max_left _ _).trans hR
  have hrj : PhysicalIncidenceProjector.threshold .axial ell a ≤ R := (le_max_right _ _).trans hR
  have hsb : s ∈ closedBall (-(R:ℂ)) a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hc := conjugate_disk hsb
  have hcn : ‖conj s+(R:ℂ)‖ ≤ a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hc
  have he := hp R hrp (conj s) hcn
  rw [whole_bank_conjugate ell hell ha hrj hsb]
  have hd : conj (1+3*(mu (conj s))⁻¹^2) = 1+3*(mu s)^2 := by
    simp only [map_add,map_one,map_mul,map_ofNat,map_pow,map_inv₀,multiplier_conjugate,inv_inv]
  rw [←hd,←map_sub,Complex.norm_conj]
  simpa [PhysicalIncidenceProjector.bankHatA,PhysicalIncidenceProjector.bankScale] using he

end RWZ.PhysicalIncidenceN1
