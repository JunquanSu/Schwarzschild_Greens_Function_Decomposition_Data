import RWZ.ExteriorCollarGeometry
import RWZ.ExteriorCollarLocality

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Only actual far-ray potential values enter this auxiliary even
completion. Locality proves its positive-x completion irrelevant. -/
noncomputable def mirrorQ (p : Parity) (ell : ℕ) (h B eta sig x : ℝ) : ℂ :=
  exteriorPotential p ell (point h B eta sig |x|)
noncomputable def mirrorPotential (p : Parity) (ell : ℕ) (h B eta sig x : ℝ) : ℂ :=
  (speed eta sig)^2*mirrorQ p ell h B eta sig x

theorem mirror_q_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) : Continuous (mirrorQ p ell h B eta sig) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd := point_far_domain ha (abs_nonneg x)
  exact ContinuousAt.comp (f := fun u : ℝ => point h B eta sig |u|)
    (exterior_potential_analytic p ell hell _ (Or.inr hd)).continuousAt
    (by unfold point; fun_prop)

theorem mirror_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) :
    Continuous (mirrorPotential p ell h B eta sig) :=
  continuous_const.mul (mirror_q_continuous p ell hell ha)

theorem mirror_potential_actual (p : Parity) (ell : ℕ) (h B eta sig : ℝ)
    {x : ℝ} (hx : x ≤ 0) : mirrorPotential p ell h B eta sig x =
      (speed eta sig)^2*exteriorPotential p ell (point h B eta sig (-x)) := by
  simp only [mirrorPotential,mirrorQ,abs_of_nonpos hx]

theorem mirror_q_tail (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ A : ℝ, 0 < A ∧ ∀ h B eta sig : ℝ, RayAdmissible h B eta sig → ∀ x : ℝ,
      ‖mirrorQ p ell h B eta sig x‖ ≤ A/(B+|x|)^2 := by
  obtain ⟨A,hA,hq⟩ := exterior_physical_tail p ell hell
  refine ⟨A,hA,?_⟩
  intro h B eta sig ha x
  have hn := point_norm_lower ha (abs_nonneg x)
  have hp : 0 < B+|x| := by linarith [admissible_height ha,abs_nonneg x]
  exact (hq _ (point_far_domain ha (abs_nonneg x))).trans
    (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hn 2))

theorem mirror_q_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) : Integrable (mirrorQ p ell h B eta sig) := by
  obtain ⟨A,hA,hq⟩ := mirror_q_tail p ell hell
  have hi : Integrable (fun x : ℝ => A/(1+x^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
  apply hi.mono' (mirror_q_continuous p ell hell ha).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hB := admissible_height ha
  apply (hq h B eta sig ha x).trans
  apply div_le_div_of_nonneg_left hA.le (by positivity : 0 < 1+x^2)
  have hm := mul_nonneg (show 0 ≤ B by linarith) (abs_nonneg x)
  nlinarith [sq_abs x]

theorem mirror_potential_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (ha : RayAdmissible h B eta sig) :
    Integrable (mirrorPotential p ell h B eta sig) :=
  (mirror_q_integrable p ell hell ha).const_mul _

/-- Uniform actual far-tail L1 control. The factor2 is harmless and
comes from splitting at t=B; no desired mass estimate is assumed. -/
theorem physical_far_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ h B eta sig : ℝ, RayAdmissible h B eta sig →
      IntegrableOn (fun t => ‖exteriorPotential p ell (point h B eta sig t)‖) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ‖exteriorPotential p ell (point h B eta sig t)‖) ≤ C/B := by
  obtain ⟨A,hA,hq⟩ := mirror_q_tail p ell hell
  refine ⟨2*A,by positivity,?_⟩
  intro h B eta sig ha
  have hB : 0 < B := by linarith [admissible_height ha]
  let f : ℝ → ℝ := fun t => ‖mirrorQ p ell h B eta sig t‖
  have hc : Continuous f := (mirror_q_continuous p ell hell ha).norm
  have hi : Integrable f := (mirror_q_integrable p ell hell ha).norm
  have he : (fun t => ‖exteriorPotential p ell (point h B eta sig t)‖) =ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [f,mirrorQ,abs_of_pos (show 0 < t from ht)]
  refine ⟨hi.integrableOn.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  have hb (t : ℝ) : f t ≤ A/B^2 := by
    apply (hq h B eta sig ha t).trans
    exact div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hB)
      (pow_le_pow_left₀ hB.le (le_add_of_nonneg_right (abs_nonneg t)) 2)
  have hfinite : (∫ t in (0:ℝ)..B, f t) ≤ A/B := by
    calc
      _ ≤ ∫ _t in (0:ℝ)..B, A/B^2 := intervalIntegral.integral_mono_on hB.le
        (hc.intervalIntegrable 0 B) intervalIntegrable_const (fun t _ => hb t)
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; field_simp; ring
  have ht (t : ℝ) (hT : t ∈ Ioi B) : f t ≤ A/t^2 := by
    have ht0 : 0 < t := hB.trans hT
    apply (hq h B eta sig ha t).trans
    exact div_le_div_of_nonneg_left hA.le (sq_pos_of_pos ht0)
      (pow_le_pow_left₀ ht0.le (by rw [abs_of_pos ht0]; linarith) 2)
  obtain ⟨hit,hbt⟩ := exterior_tail_integral_majorized hB hc.continuousOn
    (fun _ _ => norm_nonneg _) ht
  have hif : IntegrableOn f (Ioc (0:ℝ) B) := (hc.intervalIntegrable 0 B).1
  have hsplit : (∫ t in Ioi (0:ℝ), f t) = (∫ t in (0:ℝ)..B, f t)+(∫ t in Ioi B, f t) := by
    rw [←Ioc_union_Ioi_eq_Ioi hB.le,setIntegral_union _ measurableSet_Ioi hif hit,
      intervalIntegral.integral_of_le hB.le]
    exact disjoint_left.mpr (fun t ht hu => not_lt_of_ge ht.2 hu)
  rw [hsplit]
  exact (add_le_add hfinite hbt).trans_eq (by ring)

theorem mirror_mass_identity (p : Parity) (ell : ℕ) (h B eta sig : ℝ) :
    ExteriorJost.mass (mirrorPotential p ell h B eta sig) =
      ‖speed eta sig‖^2*(2*∫ t in Ioi (0:ℝ), ‖exteriorPotential p ell (point h B eta sig t)‖) := by
  unfold ExteriorJost.mass mirrorPotential mirrorQ
  simp only [norm_mul,norm_pow]
  rw [integral_const_mul]
  congr 1
  exact integral_comp_abs (f := fun t => ‖exteriorPotential p ell (point h B eta sig t)‖)

theorem physical_mirror_mass_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ h B eta sig : ℝ, RayAdmissible h B eta sig →
      ExteriorJost.mass (mirrorPotential p ell h B eta sig) ≤ C/B := by
  obtain ⟨A,hA,hq⟩ := physical_far_integral p ell hell
  refine ⟨8*A,by positivity,?_⟩
  intro h B eta sig ha
  have hB : 0 < B := by linarith [admissible_height ha]
  rw [mirror_mass_identity]
  have hn2 := pow_le_pow_left₀ (norm_nonneg (speed eta sig))
    (speed_norm_upper ha.2.2.1 ha.2.2.2) 2
  have hmass := (hq h B eta sig ha).2
  calc
    _ ≤ 4*(2*(A/B)) := mul_le_mul (by norm_num at hn2 ⊢; exact hn2)
      (mul_le_mul_of_nonneg_left hmass (by norm_num))
      (mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _))) (by norm_num)
    _ = _ := by ring

end RWZ.ExteriorCollar
