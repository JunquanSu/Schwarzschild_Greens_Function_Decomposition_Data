import RWZ.CriticalPotential
import RWZ.ExteriorInverseControls

/-! Connect the local critical estimate to the actual exterior inverse.
The first continuation is the positive horizontal approach to X=i*pi.
No claim about a complete matching path is made from this one approach. -/
namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem critical_exterior_height_positive {b : ℝ} (hb : 0 < b) (hbπ : b < π) :
    0 < exteriorHeight π b := by
  have hhalf : b/2 ∈ exteriorHeightInterval π := by
    simp only [exteriorHeightInterval,sub_self,max_self,mem_Ioo]
    constructor <;> linarith
  have hnonneg : 0 ≤ exteriorHeight π (b/2) := by
    apply le_of_tendsto exterior_height_pi_left
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < b/2 :=
      (eventually_lt_nhds (by linarith : (0:ℝ) < b/2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with a ha ha2
    have hai : a ∈ exteriorHeightInterval π := by
      simp only [exteriorHeightInterval,sub_self,max_self,mem_Ioo]
      exact ⟨ha,by linarith⟩
    exact (exterior_height_strictMono π).monotoneOn hai hhalf ha2.le
  have hbi : b ∈ exteriorHeightInterval π := by
    simpa only [exteriorHeightInterval,sub_self,max_self,mem_Ioo] using And.intro hb hbπ
  exact lt_of_le_of_lt hnonneg ((exterior_height_strictMono π) hhalf hbi (by linarith))

theorem critical_exterior_root_zero :
    Tendsto (fun h : ℝ => exteriorHeightRoot h π) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hr := exterior_height_root h π hh pi_pos
    have hb := (exterior_height_interval hr.1).1
    linarith
  · intro b hb
    let c : ℝ := min (b/2) (π/2)
    have hc : 0 < c := lt_min (by linarith) (by positivity)
    have hcb : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hcπ : c < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
    have hhpos := critical_exterior_height_positive hc hcπ
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < exteriorHeight π c :=
      (eventually_lt_nhds hhpos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hsmall
    have hr := exterior_height_root h π hh pi_pos
    have hci : c ∈ exteriorHeightInterval π := by
      simpa only [exteriorHeightInterval,sub_self,max_self,mem_Ioo] using And.intro hc hcπ
    have hrc : exteriorHeightRoot h π < c := by
      by_contra hn
      have hm := (exterior_height_strictMono π).monotoneOn hci hr.1 (not_lt.mp hn)
      rw [hr.2] at hm
      linarith
    exact hrc.trans hcb

theorem critical_exterior_polar_zero :
    Tendsto (fun b : ℝ => exteriorPolarRho b (π-b)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
  have hs : Tendsto (fun b : ℝ => Real.sin b/b) (𝓝[≠] 0) (𝓝 1) := by
    have hh := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa only [Real.cos_zero,zero_add,Real.sin_zero,sub_zero,smul_eq_mul,
      div_eq_mul_inv,mul_comm] using hh
  have hs' : Tendsto (fun b : ℝ => Real.sin b/b) (𝓝[>] 0) (𝓝 1) :=
    hs.mono_left (nhdsWithin_mono 0 (by intro b hb; simpa using ne_of_gt hb))
  have hr := hs'.inv₀ one_ne_zero
  simp only [inv_div,inv_one] at hr
  have hc : Tendsto Real.cos (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto (0:ℝ)).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hre := (tendsto_const_nhds (x := (1:ℝ))).sub (hc.mul hr)
  have him : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have ht := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  norm_num only [mul_one,sub_self,Complex.ofReal_zero,zero_mul,add_zero] at ht
  convert ht using 1
  ext b
  simp only [exteriorPolarRho,Real.cos_pi_sub,Real.sin_pi_sub]
  push_cast
  ring

/-- Actual spatial branch, not merely a solution of the exponentiated
inverse equation, reaches the critical radial point on this approach. -/
theorem critical_exterior_rho_zero :
    Tendsto (fun h : ℝ => exteriorComplexRho ((h:ℂ)+(π:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (0:ℂ)) := by
  have hr : Tendsto (fun h : ℝ => exteriorHeightRoot h π) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨critical_exterior_root_zero,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (exterior_height_interval (exterior_height_root h π hh pi_pos).1).1
  have ht := critical_exterior_polar_zero.comp hr
  convert ht using 1
  ext h
  simp only [exteriorComplexRho,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero,
    if_pos pi_pos,Complex.add_re,Complex.mul_re,sub_zero,exteriorUpperRho,Function.comp_apply]

theorem critical_exterior_inverse (h : ℝ) (hh : 0 < h) :
    criticalSourceZ (exteriorComplexRho ((h:ℂ)+(π:ℂ)*Complex.I)) = Complex.exp (h:ℂ) := by
  have hi := exterior_complex_exp_inverse ((h:ℂ)+(π:ℂ)*Complex.I) (by simpa using hh)
  rw [Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one] at hi
  unfold criticalSourceZ
  linear_combination -hi

/-- The proved local potential estimate is now instantiated for the actual
exterior RW branch. The domain is selected by a limit, not by a hand-set
matching radius or an assumed asymptotic. Frequency nu is arbitrary nonzero.
This approach theorem does not cover an entire complex matching path. -/
theorem critical_exterior_rw_scaled (ell : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ν : ℂ, ν ≠ 0 →
      sqrt ‖ν‖*‖ν*(h:ℂ)‖*sqrt ‖ν*(h:ℂ)‖*
        ‖exteriorPotential .axial ell ((h:ℂ)+(π:ℂ)*Complex.I)/ν^2-
          3/(4*(ν*(h:ℂ))^2)‖ ≤
        4*(|multipoleL ell+3|+|multipoleL ell|+123)+30 := by
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖exteriorComplexRho ((h:ℂ)+(π:ℂ)*Complex.I)‖ < 1/8 := by
    exact critical_exterior_rho_zero.norm.eventually_lt_const (by norm_num)
  have hw : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1/8 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall,hw] with h hh hr hw
  have hh0 : 0 < h := hh
  intro ν hν
  have hX : 0 < ((h:ℂ)+(π:ℂ)*Complex.I).re := by simpa using hh
  have hρne : exteriorComplexRho ((h:ℂ)+(π:ℂ)*Complex.I) ≠ 0 := by
    intro he
    have hi := (exterior_complex_inverse _ hX).1
    rw [he] at hi
    norm_num [Complex.mem_slitPlane_iff] at hi
  have hhne : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  have hhnorm : ‖(h:ℂ)‖ ≤ 1/8 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh0] using hw.le
  rw [exteriorPotential,exterior_analytic_rho_right _ hX,exteriorRadialQ]
  exact critical_rw_scaled_remainder (multipoleL ell) _ (h:ℂ) ν hρne hhne hν hr.le hhnorm
    (critical_exterior_inverse h hh)

end RWZ
