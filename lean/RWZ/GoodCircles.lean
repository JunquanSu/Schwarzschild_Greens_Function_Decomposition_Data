import RWZ.LeadingMatching

namespace RWZ
open Real Filter
open scoped Topology

noncomputable def goodRadius (n : ℕ) : ℝ := (n:ℝ)/2+1/8
noncomputable def incidenceModel (k : ℂ) : ℂ := 1+3*Complex.exp (-(4*π:ℂ)*k)

theorem good_radius_phase (n : ℕ) : sin (4*π*goodRadius n) = 1 ∧ cos (4*π*goodRadius n) = 0 := by
  have he : 4*π*goodRadius n = π/2+(n:ℝ)*(2*π) := by unfold goodRadius; ring
  rw [he,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi]
  simp

theorem good_radius_positive (n : ℕ) : 0 < goodRadius n := by unfold goodRadius; positivity

theorem good_radius_atTop : Tendsto goodRadius atTop atTop := by
  apply tendsto_atTop.2
  intro A
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop (2*A)] with n hn
  unfold goodRadius
  linarith

/-- Exact circle geometry controls the near-imaginary-axis phase. -/
theorem good_circle_cos_small (n : ℕ) (u b U : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hU : 0 ≤ U) (huU : u ≤ U)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*U^2 ≤ goodRadius n) : |cos (4*π*b)| ≤ 1/12 := by
  let R := goodRadius n
  have hR : 0 < R := good_radius_positive n
  have hbR : b ≤ R := by dsimp [R]; nlinarith [sq_nonneg u]
  have hphase : cos (4*π*b) = -sin (4*π*(b-R)) := by
    have he : 4*π*b = 4*π*R+4*π*(b-R) := by ring
    rw [he,cos_add]
    dsimp [R]
    simp only [(good_radius_phase n).1,(good_radius_phase n).2,zero_mul,one_mul,zero_sub]
  have hphabs : |cos (4*π*b)| ≤ 4*π*(R-b) := by
    rw [hphase,abs_neg]
    apply Real.abs_sin_le_abs.trans_eq
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*π),abs_of_nonpos (by linarith : b-R ≤ 0)]
    ring
  have hgeom : (R-b)*R ≤ U^2 := by
    have huSq : u^2 ≤ U^2 := sq_le_sq₀ hu hU |>.mpr huU
    have hnb : 0 ≤ (R-b)*b := mul_nonneg (sub_nonneg.mpr hbR) hb
    dsimp [R] at *
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 4*π by positivity)
  apply hphabs.trans
  apply (mul_le_mul_right hR).mp
  nlinarith

/-- The model is separated outside the fixed imaginary strip. -/
theorem incidence_model_far (u b : ℝ) (hu : log 12/(4*π) ≤ u) :
    3/4 ≤ ‖incidenceModel ((u:ℂ)-Complex.I*b)‖ := by
  have hexp : exp (-4*π*u) ≤ 1/12 := by
    have hh : log 12 ≤ 4*π*u := by
      have hp : 0 < 4*π := by positivity
      simpa [mul_comm] using (div_le_iff₀ hp).mp hu
    calc
      exp (-4*π*u) ≤ exp (-log 12) := exp_le_exp.mpr (by linarith)
      _ = 1/12 := by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<12)]; norm_num
  have he : ‖3*Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b))‖ ≤ 1/4 := by
    rw [norm_mul,Complex.norm_exp]
    simp only [Complex.neg_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,Complex.mul_im,Complex.ofReal_im,zero_mul,zero_add,mul_zero,sub_zero] 
    norm_num
    rw [show -(4*π*u) = -4*π*u by ring]
    nlinarith
  have ht := norm_sub_le (incidenceModel ((u:ℂ)-Complex.I*b))
    (3*Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))
  unfold incidenceModel at ht
  simp only [add_sub_cancel_right,norm_one] at ht
  unfold incidenceModel
  linarith
/-- The complementary near-axis model bound, including the imaginary endpoint. -/
theorem incidence_model_near (n : ℕ) (u b U : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hU : 0 ≤ U) (huU : u ≤ U)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*U^2 ≤ goodRadius n) :
    3/4 ≤ ‖incidenceModel ((u:ℂ)-Complex.I*b)‖ := by
  have hcos := good_circle_cos_small n u b U hu hb hU huU hcircle hlarge
  have hcoslo : -(1/12:ℝ) ≤ cos (4*π*b) := (abs_le.mp hcos).1
  have he0 : 0 ≤ exp (-4*π*u) := (exp_pos _).le
  have he1 : exp (-4*π*u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [pi_pos])
  have hm := mul_le_mul_of_nonneg_left hcoslo he0
  have hre : (incidenceModel ((u:ℂ)-Complex.I*b)).re =
      1+3*exp (-4*π*u)*cos (4*π*b) := by
    unfold incidenceModel
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re]
    ring_nf
  have hn := Complex.re_le_norm (incidenceModel ((u:ℂ)-Complex.I*b))
  rw [hre] at hn
  nlinarith

/-- Explicit common-circle model separation on the entire physical right quarter. -/
theorem incidence_model_good_circle (n : ℕ) (u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(log 12/(4*π))^2 ≤ goodRadius n) :
    3/4 ≤ ‖incidenceModel ((u:ℂ)-Complex.I*b)‖ := by
  by_cases hf : log 12/(4*π) ≤ u
  · exact incidence_model_far u b hf
  · exact incidence_model_near n u b (log 12/(4*π)) hu hb
      (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
      (le_of_lt (lt_of_not_ge hf)) hcircle hlarge

/-- Checked inverse<=4 consequence of the quantified regularized-incidence
matching error. The actual RWZ matching bound is NOT a hypothesis-free result
of this theorem; defining/estimating the physical a remains a separate gate. -/
theorem incidence_separation_on_good_circle (n : ℕ) (u b : ℝ) (a : ℂ)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(log 12/(4*π))^2 ≤ goodRadius n)
    (hfit : ‖(1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))*a-
      incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4) : 1/4 ≤ ‖a‖ := by
  let E := Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b))
  let F := (1-E)*a
  have hmodel := incidence_model_good_circle n u b hu hb hcircle hlarge
  have ht := norm_sub_le F (F-incidenceModel ((u:ℂ)-Complex.I*b))
  have hf : 1/2 ≤ ‖F‖ := by
    have herr : ‖F-incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4 := hfit
    simp only [sub_sub_cancel] at ht
    linarith
  have hE : ‖E‖ ≤ 1 := by
    dsimp [E]
    rw [Complex.norm_exp]
    apply exp_le_one_iff.mpr
    simp [Complex.mul_re,Complex.mul_im]
    nlinarith [pi_pos]
  have hfac : ‖1-E‖ ≤ 2 := by
    have hh := norm_sub_le (1:ℂ) E
    simp only [norm_one] at hh
    linarith
  have ha : 1/4 ≤ ‖a‖ := by
    have hh : ‖F‖ ≤ 2*‖a‖ := by
      dsimp [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    linarith
  exact ha

/-- Retained compatibility consequence. The stronger separation theorem,
not this upper bound alone, certifies absence of a zero denominator. -/
theorem incidence_inverse_on_good_circle (n : ℕ) (u b : ℝ) (a : ℂ)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(log 12/(4*π))^2 ≤ goodRadius n)
    (hfit : ‖(1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))*a-
      incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4) : ‖a⁻¹‖ ≤ 4 := by
  have ha := incidence_separation_on_good_circle n u b a hu hb hcircle hlarge hfit
  rw [norm_inv]
  rw [←one_div]
  exact (div_le_iff₀ (by linarith : 0 < ‖a‖)).mpr (by linarith)
/-- Nonzero denominator and inverse bound must be transported together. -/
theorem incidence_nonzero_on_good_circle (n : ℕ) (u b : ℝ) (a : ℂ)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(log 12/(4*π))^2 ≤ goodRadius n)
    (hfit : ‖(1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))*a-
      incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4) :
    1/4 ≤ ‖a‖ ∧ a ≠ 0 ∧ ‖a⁻¹‖ ≤ 4 := by
  have ha := incidence_separation_on_good_circle n u b a hu hb hcircle hlarge hfit
  refine ⟨ha,?_,incidence_inverse_on_good_circle n u b a hu hb hcircle hlarge hfit⟩
  intro he
  rw [he,norm_zero] at ha
  norm_num at ha

/-- Every explicit circle keeps fixed radial clearance from the horizon lattice. -/
theorem good_radius_lattice_clearance (n m : ℕ) : 1/8 ≤ |goodRadius n-(m:ℝ)/2| := by
  by_cases h : m ≤ n
  · have h' : (m:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr h
    have hp : 0 ≤ goodRadius n-(m:ℝ)/2 := by unfold goodRadius; linarith
    rw [abs_of_nonneg hp]
    unfold goodRadius
    linarith
  · have h' : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show n+1 ≤ m by omega)
    have hn : goodRadius n-(m:ℝ)/2 ≤ 0 := by unfold goodRadius; linarith
    rw [abs_of_nonpos hn]
    unfold goodRadius
    linarith

/-- Eventual inverse bound on the explicit sequence, given the independently
required uniform regularized physical matching error. -/
theorem good_circles_eventual_inverse {a : ℂ → ℂ}
    (hfit : ∀ᶠ n : ℕ in atTop, ∀ u b : ℝ, 0 ≤ u → 0 ≤ b →
      u^2+b^2=(goodRadius n)^2 →
      ‖(1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))*a ((u:ℂ)-Complex.I*b)-
        incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ u b : ℝ, 0 ≤ u → 0 ≤ b →
      u^2+b^2=(goodRadius n)^2 → ‖(a ((u:ℂ)-Complex.I*b))⁻¹‖ ≤ 4 := by
  filter_upwards [hfit,good_radius_atTop.eventually_ge_atTop (48*π*(log 12/(4*π))^2)] with n hn hlarge
  intro u b hu hb hcircle
  exact incidence_inverse_on_good_circle n u b _ hu hb hcircle hlarge (hn u b hu hb hcircle)
/-- The eventual physical consumer retains the actual separation and
nonvanishing as well as the reciprocal bound. Physical matching is still
an explicit premise of this generic bridge. -/
theorem good_circles_eventual_separation {a : ℂ → ℂ}
    (hfit : ∀ᶠ n : ℕ in atTop, ∀ u b : ℝ, 0 ≤ u → 0 ≤ b →
      u^2+b^2=(goodRadius n)^2 →
      ‖(1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))*a ((u:ℂ)-Complex.I*b)-
        incidenceModel ((u:ℂ)-Complex.I*b)‖ ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ u b : ℝ, 0 ≤ u → 0 ≤ b →
      u^2+b^2=(goodRadius n)^2 →
      1/4 ≤ ‖a ((u:ℂ)-Complex.I*b)‖ ∧
      a ((u:ℂ)-Complex.I*b) ≠ 0 ∧
      ‖(a ((u:ℂ)-Complex.I*b))⁻¹‖ ≤ 4 := by
  filter_upwards [hfit,good_radius_atTop.eventually_ge_atTop (48*π*(log 12/(4*π))^2)] with n hn hlarge
  intro u b hu hb hcircle
  exact incidence_nonzero_on_good_circle n u b _ hu hb hcircle hlarge (hn u b hu hb hcircle)
end RWZ
