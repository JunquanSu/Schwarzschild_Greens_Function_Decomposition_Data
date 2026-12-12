import RWZ.ExteriorCriticalReturnSeed

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def planeCoordinates (z : ℂ) (v : RadialState) : RadialState :=
  (Complex.exp z*(v.1-v.2)/2,Complex.exp (-z)*(v.1+v.2)/2)

theorem plane_coordinates_model (z : ℂ) :
    planeCoordinates z (actualUPCriticalPlaneState z) = (1,2*Complex.I) := by
  unfold planeCoordinates actualUPCriticalPlaneState
  rw [Complex.exp_neg]
  apply Prod.ext
  · dsimp only
    field_simp [Complex.exp_ne_zero z]
  · dsimp only
    field_simp [Complex.exp_ne_zero z]
    ring

theorem plane_coordinates_error (z : ℂ) (v u : RadialState) :
    ‖(planeCoordinates z v).1-(planeCoordinates z u).1‖ ≤ ‖Complex.exp z‖*‖v-u‖ ∧
    ‖(planeCoordinates z v).2-(planeCoordinates z u).2‖ ≤ ‖Complex.exp (-z)‖*‖v-u‖ := by
  have hf : ‖v.1-u.1‖ ≤ ‖v-u‖ := norm_fst_le (v-u)
  have hs : ‖v.2-u.2‖ ≤ ‖v-u‖ := norm_snd_le (v-u)
  have ha := (norm_add_le (v.1-u.1) (v.2-u.2)).trans (add_le_add hf hs)
  have hm := (norm_sub_le (v.1-u.1) (v.2-u.2)).trans (add_le_add hf hs)
  constructor
  · have he : (planeCoordinates z v).1-(planeCoordinates z u).1 =
        Complex.exp z*((v.1-u.1)-(v.2-u.2))/2 := by unfold planeCoordinates; dsimp only; ring
    rw [he,norm_div,norm_mul]
    norm_num only [Complex.norm_ofNat]
    have ht := mul_le_mul_of_nonneg_left hm (norm_nonneg (Complex.exp z))
    nlinarith only [ht]
  · have he : (planeCoordinates z v).2-(planeCoordinates z u).2 =
        Complex.exp (-z)*((v.1-u.1)+(v.2-u.2))/2 := by unfold planeCoordinates; dsimp only; ring
    rw [he,norm_div,norm_mul]
    norm_num only [Complex.norm_ofNat]
    have ht := mul_le_mul_of_nonneg_left ha (norm_nonneg (Complex.exp (-z)))
    nlinarith only [ht]

theorem plane_coordinates_modes (z k : ℂ) (q p : ℝ → ℂ) (t : ℝ) :
    planeCoordinates (z+k*(t:ℂ)) (q t,p t) =
      (Complex.exp z*minusMode k q p t/2,
       Complex.exp (-z)*plusMode k q p t/2) := by
  unfold planeCoordinates plusMode minusMode
  rw [Complex.exp_add,show -(z+k*(t:ℂ)) = -z+(-k)*(t:ℂ) by ring,Complex.exp_add]
  apply Prod.ext <;> dsimp only <;> ring

theorem return_initial_exponent_bound {a R : ℝ} {s : ℂ} (ha : 0 ≤ a)
    (hR : besselAffineFrameDiskCutoff a ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖Complex.exp (criticalCollarScaled s R (sqrt R))‖ ≤ Real.exp 2 ∧
    ‖Complex.exp (-criticalCollarScaled s R (sqrt R))‖ ≤ Real.exp 2 := by
  have ht : |sqrt R| ≤ sqrt R := by rw [abs_of_nonneg (sqrt_nonneg R)]
  have hg := bessel_affine_frame_disk_strip ha hR hs ht
  rw [←critical_collar_bessel_coordinate] at hg
  change -2 ≤ (criticalCollarScaled s R (sqrt R)).re ∧
    (criticalCollarScaled s R (sqrt R)).re ≤ -(1/2:ℝ) at hg
  constructor
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith)

theorem return_initial_coordinates_error (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      ‖s+(R:ℂ)‖ ≤ a →
      ‖(planeCoordinates (criticalCollarScaled s R (sqrt R))
        (criticalState ell a R B s (1/sqrt R) 0)).1-1‖ ≤ C/sqrt R ∧
      ‖(planeCoordinates (criticalCollarScaled s R (sqrt R))
        (criticalState ell a R B s (1/sqrt R) 0)).2-2*Complex.I‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := return_actual_seed ell hell ha hB
  refine ⟨max R0 (besselAffineFrameDiskCutoff a),Real.exp 2*C,
    lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have he := hb R ((le_max_left _ _).trans hR) s hs
  have hc := plane_coordinates_error (criticalCollarScaled s R (sqrt R))
    (criticalState ell a R B s (1/sqrt R) 0)
    (actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R)))
  rw [plane_coordinates_model] at hc
  have hg := return_initial_exponent_bound ha.le ((le_max_right _ _).trans hR) hs
  constructor
  · exact hc.1.trans ((mul_le_mul hg.1 he (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))
  · exact hc.2.trans ((mul_le_mul hg.2 he (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))

theorem plane_coordinates_variation (z k : ℂ) (q p : ℝ → ℂ) (t : ℝ) :
    planeCoordinates (z+k*(t:ℂ)) (q t,p t)-planeCoordinates z (q 0,p 0) =
      (Complex.exp z*(minusMode k q p t-(q 0-p 0))/2,
       Complex.exp (-z)*(plusMode k q p t-(q 0+p 0))/2) := by
  rw [plane_coordinates_modes]
  unfold planeCoordinates
  apply Prod.ext <;> (simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]; ring)

end RWZ.ExteriorCriticalReturn
