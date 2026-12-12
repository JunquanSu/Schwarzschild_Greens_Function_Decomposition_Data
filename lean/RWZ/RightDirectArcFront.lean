import RWZ.RightDirectArc
import RWZ.HorizonArcFrontBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- The actual raw front is eta/2 with uniform O(1/R_j) error, on both banks. -/
theorem right_direct_arc_front_density (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, (η = 1 ∨ η = -1) → ∀ j : ℕ, ∀ θ : ℝ,
      ‖rightDirectArcDensity p ell η j |X-Y| X Y θ-(η:ℂ)/2‖ ≤ C/goodRadius j := by
  obtain ⟨B,E,hB,hE,hb⟩ := right_direct_arc_pair_bound p ell hell X Y hX hY
  refine ⟨E/2,by positivity,?_⟩
  intro η hη j θ
  rw [right_direct_arc_pair_factor,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  rw [show (η:ℂ)/2*rightDirectArcPair p ell η j X Y θ-(η:ℂ)/2 =
    ((η:ℂ)/2)*(rightDirectArcPair p ell η j X Y θ-1) by ring,norm_mul]
  have hn : ‖(η:ℂ)/2‖ = (1/2:ℝ) := by rcases hη with rfl|rfl <;> norm_num [norm_div]
  rw [hn]
  calc
    _ ≤ (1/2:ℝ)*(E/goodRadius j) := mul_le_mul_of_nonneg_left (hb η j θ).2 (by norm_num)
    _ = _ := by ring

/-- Generic integral-error lemma reused from the earlier front API; all
physical integrability and error premises are discharged for the RIGHT basis. -/
theorem right_direct_arc_front (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (η : ℝ) (hη : η = 1 ∨ η = -1) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell η j |X-Y| X Y θ)
      atTop (𝓝 ((η:ℂ)*Real.pi/2)) := by
  obtain ⟨C,hC,hb⟩ := right_direct_arc_front_density p ell hell X Y hX hY
  have ht := horizon_arc_front_integral_limit
    (fun j => right_direct_arc_density_integrable p ell hell X Y hX hY hη j |X-Y|)
    ((η:ℂ)/2) (hb η hη)
  convert ht using 1 <;> ring

theorem right_direct_arc_upper_front (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell 1 j |X-Y| X Y θ)
      atTop (𝓝 (Real.pi/2:ℂ)) := by
  simpa only [Complex.ofReal_one,one_mul] using right_direct_arc_front p ell hell X Y hX hY 1 (Or.inl rfl)

theorem right_direct_arc_lower_front (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightDirectArcDensity p ell (-1) j |X-Y| X Y θ)
      atTop (𝓝 (-(Real.pi/2):ℂ)) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,neg_div] using
    right_direct_arc_front p ell hell X Y hX hY (-1) (Or.inr rfl)

end RWZ
