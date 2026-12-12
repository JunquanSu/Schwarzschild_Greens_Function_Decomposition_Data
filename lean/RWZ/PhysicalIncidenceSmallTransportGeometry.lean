import RWZ.PhysicalIncidenceSmallTransport

namespace RWZ.PhysicalIncidenceSmallTransport
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem physical_compact_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ∈ Icc (-1:ℝ) 1, |physicalPotential p ell X| ≤ K := by
  have hc := (physical_potential_properties p ell hell).1.abs
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).bddAbove_image hc.continuousOn
  refine ⟨max 0 B+1,by positivity,?_⟩
  intro X hX
  exact (hB ⟨X,hX,rfl⟩).trans (by linarith [le_max_right (0:ℝ) B])

theorem disk_control {a R : ℝ} {s : ℂ} (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) :
    1 ≤ R ∧ 0 < R ∧ s ≠ 0 ∧ R/2 ≤ ‖s‖ ∧ ‖s‖ ≤ 2*R := by
  have hRp : 0 < R := by linarith
  have hRn : ‖(R:ℂ)‖ = R := by simp [abs_of_pos hRp]
  have hlo : R ≤ a+‖s‖ := by
    have hh := norm_sub_le (s+(R:ℂ)) s
    simpa only [add_sub_cancel_left,hRn] using hh.trans (add_le_add_right hs ‖s‖)
  have hhi : ‖s‖ ≤ a+R := by
    have hh := norm_sub_le (s+(R:ℂ)) (R:ℂ)
    simpa only [add_sub_cancel_right,hRn] using hh.trans (add_le_add hs (le_refl ‖(R:ℂ)‖))
  have hsn : 0 < ‖s‖ := by linarith
  exact ⟨by linarith,hRp,norm_pos_iff.mp hsn,by linarith,by linarith⟩

theorem point_mem {R t : ℝ} (hR : 1 ≤ R) (ht : t ∈ Icc (0:ℝ) 1) :
    point R t ∈ Icc (-1:ℝ) 1 := by
  have hRp : 0 < R := by linarith
  have hh : 0 ≤ 1/R := (one_div_pos.mpr hRp).le
  have hh1 : 1/R ≤ 1 := (div_le_one hRp).mpr hR
  have hmul0 := mul_nonneg (show 0 ≤ 2/R by positivity) ht.1
  have hmul1 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2/R by positivity)
  have htwo : 2/R = 2*(1/R) := by ring
  rw [htwo] at hmul0 hmul1
  dsimp [point]
  rw [htwo]
  constructor <;> nlinarith

noncomputable def weight (V : ℝ → ℝ) (s : ℂ) (R t : ℝ) : ℂ :=
  (((2/R:ℝ):ℂ)*(V (point R t):ℂ))/s

theorem weight_continuous {V : ℝ → ℝ} (hV : Continuous V) (s : ℂ) (R : ℝ) :
    Continuous (weight V s R) := by unfold weight point; fun_prop

theorem weight_bound {V : ℝ → ℝ} {K a R : ℝ} {s : ℂ}
    (hK : 0 ≤ K) (hV : ∀ X ∈ Icc (-1:ℝ) 1, |V X| ≤ K)
    (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖weight V s R t‖ ≤ 4*K/R^2 := by
  obtain ⟨hR1,hRp,hs0,hlo,_⟩ := disk_control ha hR hs
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h2R : 0 ≤ 2/R := by positivity
  have hv := hV (point R t) (point_mem hR1 ht)
  calc
    _ = ((2/R)*|V (point R t)|)/‖s‖ := by
      simp [weight,norm_div,norm_mul,abs_of_pos hRp]
    _ ≤ ((2/R)*K)/‖s‖ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv h2R) hn.le
    _ ≤ ((2/R)*K)/(R/2) := div_le_div_of_nonneg_left (mul_nonneg h2R hK) (half_pos hRp) hlo
    _ = _ := by field_simp; ring

theorem coefficient_bound {a R : ℝ} {s σ : ℂ}
    (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) (hσ : σ=1 ∨ σ=-1) :
    |(σ*((2/R:ℝ):ℂ)*s).re| ≤ 4 := by
  obtain ⟨_,hRp,_,_,hhi⟩ := disk_control ha hR hs
  have hnσ : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2R : 0 ≤ 2/R := by positivity
  calc
    _ ≤ ‖σ*((2/R:ℝ):ℂ)*s‖ := Complex.abs_re_le_norm _
    _ = (2/R)*‖s‖ := by simp [norm_mul,hnσ,abs_of_pos hRp]
    _ ≤ (2/R)*(2*R) := mul_le_mul_of_nonneg_left hhi h2R
    _ = 4 := by field_simp; ring

theorem partial_mass_bound {V : ℝ → ℝ} (hVc : Continuous V) {K a R : ℝ} {s σ : ℂ}
    (hK : 0 ≤ K) (hV : ∀ X ∈ Icc (-1:ℝ) 1, |V X| ≤ K)
    (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) (hσ : σ=1 ∨ σ=-1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..u, ‖σ*weight V s R t‖) ≤ 4*K/R^2 := by
  have hnσ : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : Continuous (fun t : ℝ => ‖σ*weight V s R t‖) :=
    (continuous_const.mul (weight_continuous hVc s R)).norm
  calc
    _ ≤ ∫ _t in (0:ℝ)..u, (4*K/R^2) := by
      apply intervalIntegral.integral_mono_on hu.1 (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      simp only [norm_mul,hnσ,one_mul]
      exact weight_bound hK hV ha hR hs ⟨ht.1,ht.2.trans hu.2⟩
    _ = u*(4*K/R^2) := by simp; ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2
        (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hK) (sq_nonneg R))

end RWZ.PhysicalIncidenceSmallTransport
