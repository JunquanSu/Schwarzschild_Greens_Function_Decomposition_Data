import RWZ.SpecialFrequencyCOVertical
import RWZ.ExteriorJostBoundaryApproach

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def coRay (h σ x : ℝ) : ℂ := (h:ℂ)-speed σ*(x:ℂ)
theorem co_ray_eq (h σ x : ℝ) : coRay h σ x = exteriorRayPoint h 0 σ (-x) := by
  rw [ray_affine_identity]
  simp [coRay,sub_eq_add_neg]

theorem co_as_damping {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    (damping (-4) σ).re = 0 ∧ damping (-4) σ ≠ 0 := by
  exact ⟨by simp [damping,speed,Complex.mul_re], damping_ne_zero (by norm_num) hσ⟩

/-- Actual bank identification on the whole vertical line. No bank, CO or
unit-state premise is supplied by the caller. The coefficient is the actual
complex RW potential on the principal-Log exterior inverse. -/
theorem co_actual_vertical_state {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    (coU (exteriorRayPoint h 0 σ t),coUPrime (exteriorRayPoint h 0 σ t)) =
      (outgoingJost .axial 2 h σ (-4) t,outgoingPrime .axial 2 h σ (-4) t) := by
  let z := damping (-4) σ
  let C := Complex.exp (4*(h:ℂ))
  let W := rayPotential .axial 2 h σ
  let f := fun x => coU (coRay h σ x)/C
  let fp := fun x => -speed σ*coUPrime (coRay h σ x)/C
  have hC : C ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := (co_as_damping hσ).2
  have hz : 0 ≤ z.re := by dsimp [z]; rw [(co_as_damping hσ).1]
  have hY (x : ℝ) : 0 < (coRay h σ x).re := by
    simpa [coRay,speed,Complex.mul_re] using hh
  have hfd (x : ℝ) : HasDerivAt f (fp x) x := by
    have ha : HasDerivAt (fun w : ℂ => (h:ℂ)-speed σ*w) (-speed σ) (x:ℂ) := by
      simpa using ((hasDerivAt_id (x:ℂ)).const_mul (speed σ)).const_sub (h:ℂ)
    have hd := ((co_u_derivative (hY x)).comp (x:ℂ) ha).comp_ofReal.div_const C
    convert hd using 1
    dsimp [fp]; ring
  have hfpd (x : ℝ) : HasDerivAt fp ((z^2+W x)*f x) x := by
    have ha : HasDerivAt (fun w : ℂ => (h:ℂ)-speed σ*w) (-speed σ) (x:ℂ) := by
      simpa using ((hasDerivAt_id (x:ℂ)).const_mul (speed σ)).const_sub (h:ℂ)
    have hd := ((((co_u_prime_derivative (hY x)).comp (x:ℂ) ha).comp_ofReal).const_mul
      (-speed σ)).div_const C
    convert hd using 1
    dsimp [z,W,f,rayPotential,damping]
    rw [←co_ray_eq]
    have hv := speed_sq hσ
    ring_nf
    rw [hv]
    ring
  have hdf : deriv f = fp := funext (fun x => (hfd x).deriv)
  have hi := ray_potential_integrable .axial 2 (by norm_num) hh hσ
  have hc := ray_potential_continuous .axial 2 (by norm_num) hh σ
  have hgd (x : ℝ) : HasDerivAt (wave W z) (wavePrime W z x) x := in_derivative hz hz0 hi hc x
  have hdg : deriv (wave W z) = wavePrime W z := funext (fun x => (hgd x).deriv)
  have hgdd (x : ℝ) : HasDerivAt (deriv (wave W z)) ((z^2+W x)*wave W z x) x := by
    rw [hdg]
    exact wave_prime_derivative hz hz0 hi hc x
  have hphase (x : ℝ) : C*Complex.exp (z*(x:ℂ)) = Complex.exp (4*coRay h σ x) := by
    rw [←Complex.exp_add]
    congr 1
    dsimp [z,C,damping,coRay]
    ring
  have hu := co_vertical_unit_rows hh hσ
  have hfu : Tendsto (fun x => f x/Complex.exp (z*(x:ℂ))) atBot (𝓝 1) := by
    convert hu.1.comp tendsto_neg_atBot_atTop using 1
    funext x
    dsimp only [Function.comp_def,f]
    rw [←co_ray_eq,←hphase]
    field_simp
  have hfpu : Tendsto (fun x => deriv f x/(z*Complex.exp (z*(x:ℂ)))) atBot (𝓝 1) := by
    rw [hdf]
    convert hu.2.comp tendsto_neg_atBot_atTop using 1
    funext x
    dsimp only [Function.comp_def,fp]
    rw [←co_ray_eq,←hphase]
    dsimp [z,damping]
    field_simp [hC,hz0,speed_ne_zero hσ,Complex.exp_ne_zero]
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
    rw [co_ray_eq,neg_neg] at he0
    dsimp [outgoingJost]
    norm_num only [neg_neg]
    change _ = C*wave W z (-t)
    exact (div_eq_iff hC).mp he0 |>.trans (mul_comm _ _)
  · dsimp [fp] at he1
    rw [co_ray_eq,neg_neg] at he1
    dsimp [outgoingPrime]
    norm_num only [neg_neg]
    change _ = (-C/speed σ)*wavePrime W z (-t)
    rw [←he1]
    field_simp [hC,speed_ne_zero hσ]
    <;> ring

/-- Both actual closed-damping spatial banks equal the elementary AS
candidate. The Jost closed state already has proved nonvacuous lateral
limits; no growing-real endpoint uniqueness is invoked. -/
theorem co_actual_spatial_state {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {X : ℂ} (hX : 0 < X.re) :
    (spatialJost .axial 2 σ (-4) X,deriv (spatialJost .axial 2 σ (-4)) X) =
      (coU X,coUPrime X) := by
  have h := co_actual_vertical_state hX hσ (σ*X.im)
  rw [spatial_ray_representation X hσ] at h
  rw [←spatial_jost_ray,spatial_ray_representation X hσ] at h
  have hd := (spatial_jost_derivative_ray .axial 2 (by norm_num) hX hσ
    (by norm_num : (-4:ℂ) ≠ 0) (by rw [(co_as_damping hσ).1]) (σ*X.im)).deriv
  rw [spatial_ray_representation X hσ] at hd
  exact (Prod.ext (congrArg Prod.fst h).symm (hd.trans (congrArg Prod.snd h).symm))

end RWZ
#print axioms RWZ.co_actual_spatial_state
