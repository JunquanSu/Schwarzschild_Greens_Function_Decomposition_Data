import RWZ.GeneralASOutgoingODE
import RWZ.ExteriorJostBoundaryApproach

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def asOutgoingRay (h σ x : ℝ) : ℂ := (h:ℂ)-speed σ*(x:ℂ)
theorem as_outgoing_ray_eq (h σ x : ℝ) : asOutgoingRay h σ x=exteriorRayPoint h 0 σ (-x) := by
  rw [ray_affine_identity]
  simp [asOutgoingRay,sub_eq_add_neg]

theorem as_outgoing_as_damping (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    (damping (-(darbouxGamma (multipoleL ell):ℂ)) σ).re=0 ∧
      damping (-(darbouxGamma (multipoleL ell):ℂ)) σ ≠ 0 := by
  have hg : (darbouxGamma (multipoleL ell):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne'
  exact ⟨by simp [damping,speed,Complex.mul_re], damping_ne_zero (neg_ne_zero.mpr hg) hσ⟩

/-- The actual normalized bank on every vertical line. Both unit rows and
closed damping uniqueness are proved inputs from the new actual field. -/
theorem as_outgoing_actual_vertical_state (ell : ℕ) (hell : 2≤ell) {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    ((asOutgoingU ell) (exteriorRayPoint h 0 σ t),(asOutgoingUPrime ell) (exteriorRayPoint h 0 σ t)) =
      (outgoingJost .axial ell h σ (-(darbouxGamma (multipoleL ell):ℂ)) t,outgoingPrime .axial ell h σ (-(darbouxGamma (multipoleL ell):ℂ)) t) := by
  let z := damping (-(darbouxGamma (multipoleL ell):ℂ)) σ
  let C := Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*(h:ℂ))
  let W := rayPotential .axial ell h σ
  let f := fun x => (asOutgoingU ell) (asOutgoingRay h σ x)/C
  let fp := fun x => -speed σ*(asOutgoingUPrime ell) (asOutgoingRay h σ x)/C
  have hC : C ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := (as_outgoing_as_damping ell hell hσ).2
  have hz : 0 ≤ z.re := by dsimp [z]; rw [(as_outgoing_as_damping ell hell hσ).1]
  have hgamma : (darbouxGamma (multipoleL ell):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne'
  have hY (x : ℝ) : 0 < (asOutgoingRay h σ x).re := by
    simpa [asOutgoingRay,speed,Complex.mul_re] using hh
  have hfd (x : ℝ) : HasDerivAt f (fp x) x := by
    have ha : HasDerivAt (fun w : ℂ => (h:ℂ)-speed σ*w) (-speed σ) (x:ℂ) := by
      simpa using ((hasDerivAt_id (x:ℂ)).const_mul (speed σ)).const_sub (h:ℂ)
    have hd := ((as_outgoing_u_derivative ell (hY x)).comp (x:ℂ) ha).comp_ofReal.div_const C
    convert hd using 1
    dsimp [fp]; ring
  have hfpd (x : ℝ) : HasDerivAt fp ((z^2+W x)*f x) x := by
    have ha : HasDerivAt (fun w : ℂ => (h:ℂ)-speed σ*w) (-speed σ) (x:ℂ) := by
      simpa using ((hasDerivAt_id (x:ℂ)).const_mul (speed σ)).const_sub (h:ℂ)
    have hd := ((((as_outgoing_actual_equation ell hell (hY x)).comp (x:ℂ) ha).comp_ofReal).const_mul
      (-speed σ)).div_const C
    convert hd using 1
    dsimp [z,W,f,rayPotential,damping]
    rw [←as_outgoing_ray_eq]
    have hv := speed_sq hσ
    ring_nf
    rw [hv]
    ring
  have hdf : deriv f = fp := funext (fun x => (hfd x).deriv)
  have hi := ray_potential_integrable .axial ell hell hh hσ
  have hc := ray_potential_continuous .axial ell hell hh σ
  have hgd (x : ℝ) : HasDerivAt (wave W z) (wavePrime W z x) x := in_derivative hz hz0 hi hc x
  have hdg : deriv (wave W z) = wavePrime W z := funext (fun x => (hgd x).deriv)
  have hgdd (x : ℝ) : HasDerivAt (deriv (wave W z)) ((z^2+W x)*wave W z x) x := by
    rw [hdg]
    exact wave_prime_derivative hz hz0 hi hc x
  have hphase (x : ℝ) : C*Complex.exp (z*(x:ℂ)) = Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*asOutgoingRay h σ x) := by
    rw [←Complex.exp_add]
    congr 1
    dsimp [z,C,damping,asOutgoingRay]
    ring
  have hu := as_outgoing_vertical_unit_rows ell hell hh hσ
  have hfu : Tendsto (fun x => f x/Complex.exp (z*(x:ℂ))) atBot (𝓝 1) := by
    convert hu.1.comp tendsto_neg_atBot_atTop using 1
    funext x
    dsimp only [Function.comp_def,f]
    rw [←as_outgoing_ray_eq,←hphase]
    field_simp
  have hfpu : Tendsto (fun x => deriv f x/(z*Complex.exp (z*(x:ℂ)))) atBot (𝓝 1) := by
    rw [hdf]
    convert hu.2.comp tendsto_neg_atBot_atTop using 1
    funext x
    dsimp only [Function.comp_def,fp]
    rw [←as_outgoing_ray_eq,←hphase]
    dsimp [z,damping]
    field_simp [hgamma,hC,hz0,speed_ne_zero hσ,Complex.exp_ne_zero]
    <;> ring
  have hgu : Tendsto (fun x => wave W z x/Complex.exp (z*(x:ℂ))) atBot (𝓝 1) := by
    simpa [wave] using envelope_atBot hz hz0 hi hc
  have hgpu : Tendsto (fun x => deriv (wave W z) x/(z*Complex.exp (z*(x:ℂ)))) atBot (𝓝 1) := by
    rw [hdg]
    have ht := (envelope_atBot hz hz0 hi hc).add ((flux_atBot hz hz0 hi hc).div_const z)
    simp only [zero_div,add_zero] at ht
    convert ht using 1
    funext x
    dsimp [wavePrime]
    field_simp [hz0,Complex.exp_ne_zero]
    <;> ring
  have he := co_closed_unit_unique (by fun_prop : Continuous (fun x => z^2+W x)) z hz hz0
    (fun x => (hfd x).differentiableAt.hasDerivAt)
    (by rw [hdf]; exact hfpd)
    (fun x => (hgd x).differentiableAt.hasDerivAt) hgdd hfu hfpu hgu hgpu
  have he0 := congrFun he (-t)
  have he1 : fp (-t) = wavePrime W z (-t) := by
    rw [←hdf,he,hdg]
  apply Prod.ext
  · dsimp [f] at he0
    rw [as_outgoing_ray_eq,neg_neg] at he0
    dsimp [outgoingJost]
    norm_num only [neg_neg]
    change _ = C*wave W z (-t)
    exact (div_eq_iff hC).mp he0 |>.trans (mul_comm _ _)
  · dsimp [fp] at he1
    rw [as_outgoing_ray_eq,neg_neg] at he1
    dsimp [outgoingPrime]
    norm_num only [neg_neg]
    change _ = (-C/speed σ)*wavePrime W z (-t)
    rw [←he1]
    field_simp [hC,speed_ne_zero hσ]
    <;> ring


end RWZ
