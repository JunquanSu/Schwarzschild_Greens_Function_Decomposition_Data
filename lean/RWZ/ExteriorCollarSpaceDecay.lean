import RWZ.ExteriorCollarSpaceODE

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

theorem base_mem_domain {h B sig : ℝ} (hh : 0 < h) (hB : farHeight < B)
    (hsig : sig = 1 ∨ sig = -1) : base h B sig ∈ spatialDomain sig := by
  change 0 < (base h B sig).re ∧ farHeight < sig*(base h B sig).im
  rcases hsig with rfl|rfl <;> simpa [base] using And.intro hh hB

theorem forward_base_norm {h B eta sig t : ℝ} (hh : 0 < h) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (ht : 0 ≤ t) :
    h/2 ≤ ‖forwardPoint (base h B sig) eta sig t‖ := by
  let Y := forwardPoint (base h B sig) eta sig t
  have him := Complex.abs_im_le_norm Y
  rw [forward_abs_im (base_mem_domain hh hB hsig) hsig ht] at him
  have hbim : sig*(base h B sig).im = B := by rcases hsig with rfl|rfl <;> simp [base]
  rw [hbim] at him
  have hre := Complex.re_le_norm Y
  rw [forward_re] at hre
  have hbre : (base h B sig).re = h := by simp [base]
  rw [hbre] at hre
  have he := mul_le_mul_of_nonneg_right (abs_le.mp heta).1 ht
  have hB0 : 0 < B := by linarith [far_height_large]
  dsimp only [Y] at him hre ⊢
  nlinarith [norm_nonneg (forwardPoint (base h B sig) eta sig t)]

/-- Uniform horizontal decay of the actual forward-ray mass. It holds
for ALL high starting heights, not just for an auxiliary coefficient. -/
theorem spatial_large_real_mass (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R C : ℝ, 8 < R ∧ 0 < C ∧ ∀ h B eta sig : ℝ,
      R ≤ h → farHeight < B → |eta| ≤ 1/4 → (sig = 1 ∨ sig = -1) →
      ExteriorJost.mass (spatialPotential p ell (base h B sig) eta sig) ≤ C/h := by
  obtain ⟨R,hR,hdom⟩ := ExteriorJost.right_far_domain
  obtain ⟨A,hA,hq⟩ := exterior_physical_tail p ell hell
  refine ⟨2*R,40*A,by linarith,by positivity,?_⟩
  intro h B eta sig hhR hB heta hsig
  have hh : 0 < h := by linarith
  have hX := base_mem_domain hh hB hsig
  let W := spatialPotential p ell (base h B sig) eta sig
  let f : ℝ → ℝ := fun t => ‖W t‖
  have hc : Continuous f := (spatial_potential_continuous p ell hell hX heta hsig).norm
  have hi : Integrable f := (spatial_potential_integrable p ell hell hX heta hsig).norm
  have hv2 : ‖speed eta sig‖^2 ≤ 4 := by
    have hb := pow_le_pow_left₀ (norm_nonneg (speed eta sig)) (speed_norm_upper heta hsig) 2
    norm_num at hb ⊢
    exact hb
  have hfar (t : ℝ) (ht : 0 ≤ t) : forwardPoint (base h B sig) eta sig t ∈ exteriorFarDomain :=
    forward_large_far hX heta hsig ht hdom
      (by have hn := forward_base_norm hh hB heta hsig ht; linarith)
  have hbase (t : ℝ) : f t ≤ 16*A/h^2 := by
    have hn := forward_base_norm hh hB heta hsig (abs_nonneg t)
    have hn0 : 0 < ‖forwardPoint (base h B sig) eta sig |t|‖ := by linarith
    have hb : ‖exteriorPotential p ell (forwardPoint (base h B sig) eta sig |t|)‖ ≤ 4*A/h^2 := by
      apply (hq _ (hfar |t| (abs_nonneg t))).trans
      apply (div_le_div_iff₀ (sq_pos_of_pos hn0) (sq_pos_of_pos hh)).mpr
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ h/2) hn 2
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*A)
      nlinarith
    dsimp [f,W,spatialPotential]
    rw [norm_mul,norm_pow]
    exact (mul_le_mul hv2 hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht (t : ℝ) (hth : t ∈ Ioi h) : f t ≤ (4*A)/t^2 := by
    have ht0 : 0 < t := hh.trans hth
    have hn : t ≤ ‖forwardPoint (base h B sig) eta sig t‖ := by
      have hb := Complex.abs_im_le_norm (forwardPoint (base h B sig) eta sig t)
      rw [forward_abs_im hX hsig ht0.le] at hb
      have hbim : sig*(base h B sig).im = B := by rcases hsig with rfl|rfl <;> simp [base]
      rw [hbim] at hb
      linarith [far_height_large]
    have hb : ‖exteriorPotential p ell (forwardPoint (base h B sig) eta sig t)‖ ≤ A/t^2 :=
      (hq _ (hfar t ht0.le)).trans
        (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos ht0) (pow_le_pow_left₀ ht0.le hn 2))
    dsimp [f,W,spatialPotential]
    rw [abs_of_pos ht0,norm_mul,norm_pow]
    exact (mul_le_mul hv2 hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hf : (∫ t in (0:ℝ)..h, f t) ≤ 16*A/h := by
    calc
      _ ≤ ∫ _t in (0:ℝ)..h, 16*A/h^2 := intervalIntegral.integral_mono_on hh.le
        (hc.intervalIntegrable 0 h) intervalIntegrable_const (fun t _ => hbase t)
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; field_simp <;> ring
  obtain ⟨hit,hbt⟩ := exterior_tail_integral_majorized hh hc.continuousOn (fun _ _ => norm_nonneg _) ht
  have hif : IntegrableOn f (Ioc (0:ℝ) h) := (hc.intervalIntegrable 0 h).1
  have hsplit : (∫ t in Ioi (0:ℝ), f t) = (∫ t in (0:ℝ)..h, f t)+(∫ t in Ioi h, f t) := by
    rw [←Ioc_union_Ioi_eq_Ioi hh.le,setIntegral_union _ measurableSet_Ioi hif hit,
      intervalIntegral.integral_of_le hh.le]
    exact disjoint_left.mpr (fun t ht hu => not_lt_of_ge ht.2 hu)
  have hmass : ExteriorJost.mass W = 2*∫ t in Ioi (0:ℝ), f t := by
    change (∫ t : ℝ, f t) = _
    have he : (fun t => f |t|) = f := by funext t; simp only [f,W,spatialPotential,abs_abs]
    calc
      _ = ∫ t : ℝ, f |t| := congrArg (fun g : ℝ → ℝ => ∫ t, g t) he.symm
      _ = _ := integral_comp_abs
  change ExteriorJost.mass W ≤ _
  rw [hmass,hsplit]
  exact (mul_le_mul_of_nonneg_left (add_le_add hf hbt) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end RWZ.ExteriorCollar
