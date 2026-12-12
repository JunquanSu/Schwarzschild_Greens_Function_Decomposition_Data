import RWZ.ExteriorInverseCAS

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

/-- A genuine sector around both vertical rays, including negative Re X.
The positive horizontal sector overlaps both components. -/
def exteriorFarSector (X : ℂ) : Prop := X.re > ‖X‖/2 ∨ |X.im| > ‖X‖/2

def exteriorFarDomain : Set ℂ :=
  {X | 8 < ‖X‖ ∧ Real.log (2*‖X‖)+Real.pi < ‖X‖/8 ∧ exteriorFarSector X}

theorem exterior_far_domain_open : IsOpen exteriorFarDomain := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hn : 2*‖X‖ ≠ 0 := by have hh := hX.1; positivity
  have hl : ContinuousAt (fun Y : ℂ => Real.log (2*‖Y‖)+Real.pi) X :=
    ((continuousAt_const.mul continuous_norm.continuousAt).log hn).add_const _
  have hs : IsOpen {Y | exteriorFarSector Y} := by
    unfold exteriorFarSector
    exact (isOpen_lt (by fun_prop) Complex.continuous_re).union
      (isOpen_lt (by fun_prop) (Complex.continuous_im.abs))
  filter_upwards [continuous_norm.continuousAt.tendsto.eventually (eventually_gt_nhds hX.1),
    hl.eventually_lt (continuous_norm.continuousAt.div_const 8) hX.2.1,
    hs.mem_nhds hX.2.2] with Y hY1 hY2 hY3
  exact ⟨hY1,hY2,hY3⟩

theorem exterior_far_log_threshold :
    ∃ R : ℝ, 8 < R ∧ ∀ r ≥ R, Real.log (2*r)+Real.pi < r/8 := by
  have hl := Real.isLittleO_log_id_atTop.def (by norm_num : (0:ℝ) < 1/16)
  have ha : ∀ᶠ r : ℝ in atTop, Real.log (2*r)+Real.pi < r/8 := by
    filter_upwards [hl,eventually_gt_atTop (max 8 (16*(Real.log 2+Real.pi)))] with r hr hb
    have hr0 : 0 < r := by linarith [le_max_left (8:ℝ) (16*(Real.log 2+Real.pi))]
    have hc : 16*(Real.log 2+Real.pi) < r := lt_of_le_of_lt (le_max_right _ _) hb
    rw [Real.log_mul (by norm_num) hr0.ne']
    simp only [Real.norm_eq_abs,abs_of_pos hr0,id_eq] at hr
    linarith [le_abs_self (Real.log r)]
  obtain ⟨R,hR⟩ := eventually_atTop.1 ha
  refine ⟨max R 8+1,by linarith [le_max_right R 8],?_⟩
  intro r hr
  exact hR r (by linarith [le_max_left R 8])

theorem exterior_inverse_log_norm {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖Complex.log w‖ ≤ Real.log ‖w‖+Real.pi := by
  unfold Complex.log
  calc
    _ ≤ ‖(Real.log ‖w‖:ℂ)‖+‖(Complex.arg w:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = Real.log ‖w‖+|Complex.arg w| := by
      simp [norm_mul,abs_of_nonneg (Real.log_nonneg hw)]
    _ ≤ _ := add_le_add_left (Complex.abs_arg_le_pi w) _

theorem exterior_far_radial_bounds {X ρ : ℂ} (hX : X ∈ exteriorFarDomain)
    (hρ : ρ ∈ closedBall X (‖X‖/4)) :
    ‖X‖/2 ≤ ‖ρ-1‖ ∧ ‖ρ-1‖ ≤ 2*‖X‖ ∧ 3*‖X‖/4 ≤ ‖ρ‖ := by
  have hd : ‖ρ-X‖ ≤ ‖X‖/4 := mem_closedBall.mp hρ
  have hn := norm_sub_norm_le X ρ
  rw [norm_sub_rev X ρ] at hn
  have hm := norm_sub_norm_le ρ (1:ℂ)
  have hupper : ‖ρ‖ ≤ ‖ρ-X‖+‖X‖ := by simpa using norm_add_le (ρ-X) X
  have htop : ‖ρ-1‖ ≤ ‖ρ‖+1 := by simpa using norm_sub_le ρ (1:ℂ)
  norm_num only [norm_one] at hm
  exact ⟨by linarith [hX.1],by linarith [hX.1],by linarith⟩

theorem exterior_far_radial_slit {X ρ : ℂ} (hX : X ∈ exteriorFarDomain)
    (hρ : ρ ∈ closedBall X (‖X‖/4)) : ρ-1 ∈ Complex.slitPlane := by
  have hd : ‖ρ-X‖ ≤ ‖X‖/4 := mem_closedBall.mp hρ
  change 0 < (ρ-1).re ∨ (ρ-1).im ≠ 0
  rcases hX.2.2 with hright|hvertical
  · left
    have hb := (Complex.abs_re_le_norm (ρ-X)).trans hd
    simp only [sub_re] at hb
    simp only [sub_re,one_re]
    linarith [(abs_le.mp hb).1,hX.1]
  · right
    intro he
    have hb := (Complex.abs_im_le_norm (ρ-X)).trans hd
    simp only [sub_im,one_im,sub_zero] at he hb
    rw [he,zero_sub,abs_neg] at hb
    linarith [norm_nonneg X]

noncomputable def exteriorFarPhi (X ρ : ℂ) : ℂ := X-Complex.log (ρ-1)

theorem exterior_far_phi_bound {X ρ : ℂ} (hX : X ∈ exteriorFarDomain)
    (hρ : ρ ∈ closedBall X (‖X‖/4)) :
    ‖exteriorFarPhi X ρ-X‖ ≤ ‖X‖/8 := by
  obtain ⟨hl,hu,_⟩ := exterior_far_radial_bounds hX hρ
  have hn : 0 < ‖ρ-1‖ := by linarith [hX.1]
  have he : exteriorFarPhi X ρ-X = -Complex.log (ρ-1) := by unfold exteriorFarPhi; ring
  rw [he,norm_neg]
  calc
    _ ≤ Real.log ‖ρ-1‖+Real.pi := exterior_inverse_log_norm (by linarith [hX.1])
    _ ≤ Real.log (2*‖X‖)+Real.pi := add_le_add_right (Real.log_le_log hn hu) _
    _ ≤ _ := hX.2.1.le

theorem exterior_far_phi_derivative {X ρ : ℂ} (hX : X ∈ exteriorFarDomain)
    (hρ : ρ ∈ closedBall X (‖X‖/4)) :
    HasDerivAt (exteriorFarPhi X) (-(ρ-1)⁻¹) ρ := by
  have hd := (Complex.hasDerivAt_log (exterior_far_radial_slit hX hρ)).comp ρ
    ((hasDerivAt_id ρ).sub_const 1)
  simpa only [mul_one] using hd.const_sub X

theorem exterior_far_phi_lipschitz {X u v : ℂ} (hX : X ∈ exteriorFarDomain)
    (hu : u ∈ closedBall X (‖X‖/4)) (hv : v ∈ closedBall X (‖X‖/4)) :
    ‖exteriorFarPhi X u-exteriorFarPhi X v‖ ≤ (1/2:ℝ)*‖u-v‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ρ hρ => (exterior_far_phi_derivative hX hρ).hasDerivWithinAt)
    _ (convex_closedBall X (‖X‖/4)) hv hu
  intro ρ hρ
  rw [norm_neg,norm_inv]
  have hb := (exterior_far_radial_bounds hX hρ).1
  have hp : 0 < ‖ρ-1‖ := by linarith [hX.1]
  have ht : 2 ≤ ‖ρ-1‖ := by linarith [hX.1]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht

end RWZ
