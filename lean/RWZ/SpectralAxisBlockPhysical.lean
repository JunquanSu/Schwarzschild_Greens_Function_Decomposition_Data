import RWZ.SpectralAxisBlockNeighborhood
import RWZ.SpectralAxisBlockCongruence
import RWZ.ActualFiniteSpectralContourCut

namespace RWZ.SpectralAxisBlock
open Set Filter Complex Metric MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

theorem actual_jump_y (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    {y : ℝ} (hy : y<0) :
    integrand p ell hell 1 T X Y (point 1 0 y)-
      integrand p ell hell (-1) T X Y (point 1 0 y)=cutJump p ell hell T X Y (-y) := by
  have he : point 1 0 y= -I*((-y:ℝ):ℂ) := by simp [point];ring
  rw [he,actual_integrand_cut p ell hell (Or.inl rfl) T X Y (neg_pos.mpr hy),
    actual_integrand_cut p ell hell (Or.inr rfl) T X Y (neg_pos.mpr hy)]
  unfold cutJump
  ring

/-- Actual paired cut-axis block, with ONE retained AS residue and the
literal missing full-cut integral. Every geometry window and regular part
is derived. No matching, W/nonzero, analyticity, residue or L1 premise is
supplied by the physical caller. Frequency zero is explicitly excluded. -/
theorem actual_axis_block_restoration (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (T X Y : ℝ) :
    ∃ (β : ℂ) (d : ℝ),0<d ∧
      (v=darbouxGamma (multipoleL ell)→β=I*Complex.exp (-(v:ℂ)*(T:ℂ))*asResidueS p ell X Y) ∧
      (v≠darbouxGamma (multipoleL ell)→β=0) ∧
      ∀w b t : ℝ,0<w→b< -v→ -v<t→t<0→
        (uIcc (-w) w ×ℂ uIcc b t)⊆ball (cutPoint v) d→
        RightIntegrable (integrand p ell hell 1 T X Y) w b t ∧
        LeftIntegrable (integrand p ell hell (-1) T X Y) w b t ∧
        IntervalIntegrable (cutJump p ell hell T X Y) volume (-t) (-b) ∧
        rightOpen (integrand p ell hell 1 T X Y) w b t+
          leftOpen (integrand p ell hell (-1) T X Y) w b t=
          (2*Real.pi:ℂ)*I*β+I*(∫ν in -t..-b,cutJump p ell hell T X Y ν) := by
  obtain ⟨β,Hp,Hm,d,hd,hAS,hn,hpA,hmA,hpE,hmE⟩ := actual_common_neighborhood p ell hell hv T X Y
  refine ⟨β,d,hd,hAS,hn,?_⟩
  intro w b t hw hb ht ht0 hK
  have hbt : b<t := hb.trans ht
  have hcp := cut_point_components v
  have hb' : b<(cutPoint v).im := by rwa [hcp.2]
  have ht' : (cutPoint v).im<t := by rwa [hcp.2]
  have hsubp : (uIcc (0:ℝ) w ×ℂ uIcc b t)⊆ball (cutPoint v) d := by
    intro z hz
    apply hK
    change z.re∈uIcc (-w) w ∧ z.im∈uIcc b t
    change z.re∈uIcc 0 w ∧ z.im∈uIcc b t at hz
    rw [uIcc_of_le hw.le] at hz
    rw [uIcc_of_le (by linarith : -w≤w)]
    exact ⟨⟨by linarith [hz.1.1],hz.1.2⟩,hz.2⟩
  have hsubm : (uIcc (-w) (0:ℝ) ×ℂ uIcc b t)⊆ball (cutPoint v) d := by
    intro z hz
    apply hK
    change z.re∈uIcc (-w) w ∧ z.im∈uIcc b t
    change z.re∈uIcc (-w) 0 ∧ z.im∈uIcc b t at hz
    rw [uIcc_of_le (by linarith : -w≤0)] at hz
    rw [uIcc_of_le (by linarith : -w≤w)]
    exact ⟨⟨hz.1.1,by linarith [hz.1.2]⟩,hz.2⟩
  have hp := right_congr_on_punctured hcp.1 hw hb' ht'
    (fun z hz hne=>hpE z (hsubp hz) hne)
  have hm := left_congr_on_punctured hcp.1 hw hb' ht'
    (fun z hz hne=>hmE z (hsubm hz) hne)
  have hmodel := regular_pair_with_common_pole Hp Hm (cutPoint v) β hcp.1 hw hb' ht'
    (hpA.mono hsubp) (hmA.mono hsubm)
  have hnot : ∀ᵐy : ℝ ∂volume,y≠ -v := by simpa using (Set.countable_singleton (-v)).ae_not_mem volume
  have hEq : (fun y=>Hp (point 1 0 y)-Hm (point 1 0 y))=ᵐ[volume.restrict (uIoc b t)]
      (fun y=>cutJump p ell hell T X Y (-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae hnot] with y hy hny
    have hy' := uIoc_subset_uIcc hy
    rw [uIcc_of_le hbt.le] at hy'
    have hne : point 1 0 y≠cutPoint v := by
      intro he
      have hi := congrArg Complex.im he
      rw [(point_components 1 0 y).2,hcp.2] at hi
      exact hny hi
    have hk := hsubp (point_in_rectangle left_mem_uIcc (by rwa [uIcc_of_le hbt.le]))
    have hpe := hpE _ hk hne
    have hme := hmE _ hk hne
    rw [←actual_jump_y p ell hell T X Y (hy'.2.trans_lt ht0)]
    linear_combination -hpe+hme
  have hJy := hmodel.2.2.1.congr hEq
  have hJν : IntervalIntegrable (cutJump p ell hell T X Y) volume (-t) (-b) := by
    simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg.mp hJy).symm
  have hInt : (∫y in b..t,Hp (point 1 0 y)-Hm (point 1 0 y))=
      ∫ν in -t..-b,cutJump p ell hell T X Y ν := by
    rw [intervalIntegral.integral_congr_ae_restrict hEq,intervalIntegral.integral_comp_neg]
  refine ⟨hp.1.mpr hmodel.1,hm.1.mpr hmodel.2.1,hJν,?_⟩
  rw [hp.2,hm.2,hmodel.2.2.2,hInt]

end RWZ.SpectralAxisBlock
