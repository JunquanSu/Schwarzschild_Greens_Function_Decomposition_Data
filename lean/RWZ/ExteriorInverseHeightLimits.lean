import RWZ.ExteriorInverseHeight

namespace RWZ
open Real Set Filter
open scoped Topology

theorem exterior_height_interval_nonempty {y : ℝ} (hy : 0 < y) : max 0 (y-Real.pi) < y := by
  exact max_lt hy (by linarith [Real.pi_pos])

theorem exterior_height_left_interval {y : ℝ} (hy : 0 < y) :
    ∀ᶠ b in 𝓝[>] (max 0 (y-Real.pi)), b ∈ exteriorHeightInterval y :=
  Ioo_mem_nhdsGT (exterior_height_interval_nonempty hy)

theorem exterior_height_right_interval {y : ℝ} (hy : 0 < y) :
    ∀ᶠ b in 𝓝[<] y, b ∈ exteriorHeightInterval y :=
  Ioo_mem_nhdsLT (exterior_height_interval_nonempty hy)

theorem exterior_height_left_subcritical {y : ℝ} (hy : 0 < y) (hyπ : y < Real.pi) :
    Tendsto (exteriorHeight y) (𝓝[>] (0:ℝ)) atBot := by
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy hyπ
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ : Tendsto (fun b : ℝ => y-b) (𝓝[>] 0) (𝓝 y) := by
    simpa only [sub_zero] using hb.const_sub y
  have hsin := (Real.continuous_sin.tendsto y).comp hφ
  have hcos := (Real.continuous_cos.tendsto y).comp hφ
  have hi : ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ exteriorHeightInterval y := by
    simpa only [max_eq_left (by linarith : y-Real.pi ≤ 0)] using exterior_height_left_interval hy
  have hr : Tendsto (fun b : ℝ => b/Real.sin (y-b)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [zero_div] using hb.div hsin hs.ne',?_⟩
    filter_upwards [hi] with b hbi
    obtain ⟨hb0,hφ0,hφπ⟩ := exterior_height_interval hbi
    exact div_pos hb0 (Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ)
  have hone : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have hf := hone.add ((hb.mul hcos).div hsin hs.ne')
  simpa only [exteriorHeight] using hf.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hr)

theorem exterior_height_right {y : ℝ} (hy : 0 < y) :
    Tendsto (exteriorHeight y) (𝓝[<] y) atTop := by
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] y) (𝓝 y) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ : Tendsto (fun b : ℝ => y-b) (𝓝[<] y) (𝓝 0) := by
    simpa only [sub_self] using hb.const_sub y
  have hsin : Tendsto (fun b : ℝ => Real.sin (y-b)) (𝓝[<] y) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [Real.sin_zero] using (Real.continuous_sin.tendsto (0:ℝ)).comp hφ,?_⟩
    filter_upwards [exterior_height_right_interval hy] with b hbi
    have hi := exterior_height_interval hbi
    exact Real.sin_pos_of_pos_of_lt_pi hi.2.1 hi.2.2
  have hcos : Tendsto (fun b : ℝ => Real.cos (y-b)) (𝓝[<] y) (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto (0:ℝ)).comp hφ
  have hinv := tendsto_inv_nhdsGT_zero.comp hsin
  have hnum : Tendsto (fun b : ℝ => b*Real.cos (y-b)) (𝓝[<] y) (𝓝 y) := by
    simpa only [mul_one] using hb.mul hcos
  have hg := hnum.pos_mul_atTop hy hinv
  have hr := hb.pos_mul_atTop hy hinv
  have hl := Real.tendsto_log_atTop.comp hr
  have hone : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[<] y) (𝓝 1) := tendsto_const_nhds
  have ht := (hone.add_atTop hg).atTop_add_atTop hl
  simpa only [exteriorHeight,div_eq_mul_inv] using ht

theorem exterior_height_left_supercritical {y : ℝ} (hyπ : Real.pi < y) :
    Tendsto (exteriorHeight y) (𝓝[>] (y-Real.pi)) atBot := by
  have hy : 0 < y := Real.pi_pos.trans hyπ
  have ha : 0 < y-Real.pi := sub_pos.mpr hyπ
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] (y-Real.pi)) (𝓝 (y-Real.pi)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ : Tendsto (fun b : ℝ => y-b) (𝓝[>] (y-Real.pi)) (𝓝 Real.pi) := by
    convert hb.const_sub y using 1
    ring
  have hs0 : Tendsto (fun b : ℝ => Real.sin (y-b)) (𝓝[>] (y-Real.pi)) (𝓝 0) := by
    simpa only [Real.sin_pi] using (Real.continuous_sin.tendsto Real.pi).comp hφ
  have hcos : Tendsto (fun b : ℝ => Real.cos (y-b)) (𝓝[>] (y-Real.pi)) (𝓝 (-1)) := by
    simpa only [Real.cos_pi] using (Real.continuous_cos.tendsto Real.pi).comp hφ
  have hi : ∀ᶠ b in 𝓝[>] (y-Real.pi), b ∈ exteriorHeightInterval y := by
    simpa only [max_eq_right ha.le] using exterior_height_left_interval hy
  have hsin : Tendsto (fun b : ℝ => Real.sin (y-b)) (𝓝[>] (y-Real.pi)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hs0,?_⟩
    filter_upwards [hi] with b hbi
    have hh := exterior_height_interval hbi
    exact Real.sin_pos_of_pos_of_lt_pi hh.2.1 hh.2.2
  have hlogb := hb.log ha.ne'
  have hmulLog := (Real.continuous_mul_log.tendsto (0:ℝ)).comp hs0
  have hnum := (hs0.add (hb.mul hcos)).add ((hs0.mul hlogb).sub hmulLog)
  have hnum' : Tendsto (fun b : ℝ => exteriorHeight y b*Real.sin (y-b))
      (𝓝[>] (y-Real.pi)) (𝓝 (-(y-Real.pi))) := by
    have ht : Tendsto (fun b : ℝ => Real.sin (y-b)+b*Real.cos (y-b)+
        (Real.sin (y-b)*Real.log b-Real.sin (y-b)*Real.log (Real.sin (y-b))))
        (𝓝[>] (y-Real.pi)) (𝓝 (-(y-Real.pi))) := by
      convert hnum using 1 <;> simp <;> ring
    apply ht.congr'
    filter_upwards [hi] with b hbi
    obtain ⟨hb0,hφ0,hφπ⟩ := exterior_height_interval hbi
    have hs := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
    unfold exteriorHeight
    rw [Real.log_div hb0.ne' hs.ne']
    field_simp
    ring
  have ht := hnum'.neg_mul_atTop (neg_neg_of_pos ha) (tendsto_inv_nhdsGT_zero.comp hsin)
  apply ht.congr'
  filter_upwards [hi] with b hbi
  have hh := exterior_height_interval hbi
  have hs := (Real.sin_pos_of_pos_of_lt_pi hh.2.1 hh.2.2).ne'
  field_simp

end RWZ
