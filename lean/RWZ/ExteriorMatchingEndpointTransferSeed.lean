import RWZ.ExteriorMatchingEndpointTransfer

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

theorem transfer_start_point {R : ℝ} (hR : 0 < R) :
    fixedCollarPoint R (-Real.sqrt R) = matchingPoint R := by
  have he := fixed_collar_descent_point (ne_of_gt hR) 0 (-Real.sqrt R)
  rw [transfer_start_time hR,matching_descent_point] at he
  exact he.symm

/-- Exact physical initial endpoint in the affine Bessel row convention
(U,U_X/s). BOTH signs are derived from the actual descent state. -/
theorem transfer_initial_endpoint (ell : ℕ) (a B : ℝ) {R : ℝ} (hR : 0 < R) (s : ℂ) :
    transferState ell a R B s (-Real.sqrt R) =
      (Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*(endpointFamily ell a R B s).1,
       -Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*(endpointFamily ell a R B s).2) := by
  have hphase : Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*Complex.exp (s*matchingPoint R) =
      Complex.exp (s*(Complex.I*(Real.pi:ℂ))) := by
    rw [←affine_bessel_coordinate (ne_of_gt hR),transfer_start_point hR,←Complex.exp_add]
    congr 1
    ring
  simp only [transferState,transfer_start_time hR,endpointFamily,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext
  · dsimp only
    calc
      _ = (Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*Complex.exp (s*matchingPoint R))*
          (actualState ell a R B s (matchingTime R B)).1 :=
        (congrArg (fun c : ℂ => c*(actualState ell a R B s (matchingTime R B)).1) hphase).symm
      _ = _ := by ring
  · dsimp only
    rw [show -Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*
        (Complex.exp (s*matchingPoint R)*(actualState ell a R B s (matchingTime R B)).2) =
      -(Complex.exp (-affineBesselPoint s R (-Real.sqrt R))*Complex.exp (s*matchingPoint R))*
        (actualState ell a R B s (matchingTime R B)).2 by ring,hphase]

theorem transfer_initial_unit_rows (ell : ℕ) (a B : ℝ) {R : ℝ} (hR : 0 < R) (s : ℂ) :
    (transferState ell a R B s (-Real.sqrt R)).1/Complex.exp (-affineBesselPoint s R (-Real.sqrt R)) =
      (endpointFamily ell a R B s).1 ∧
    (transferState ell a R B s (-Real.sqrt R)).2/(-Complex.exp (-affineBesselPoint s R (-Real.sqrt R))) =
      (endpointFamily ell a R B s).2 := by
  rw [transfer_initial_endpoint ell a B hR s]
  simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr (Complex.exp_ne_zero _))]
  exact ⟨trivial,trivial⟩

/-- The affine initial-data error is the already established ACTUAL
whole-disk endpoint error. It is not a seed/matching assumption. -/
theorem transfer_initial_sqrt_error (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖(transferState ell a R B s (-Real.sqrt R)).1/Complex.exp (-affineBesselPoint s R (-Real.sqrt R))-1‖ ≤ C/Real.sqrt R ∧
      ‖(transferState ell a R B s (-Real.sqrt R)).2/(-Complex.exp (-affineBesselPoint s R (-Real.sqrt R)))-1‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_endpoint_sqrt_error ell hell ha hB
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R s hR hs
  have hRp : 0 < R := hR0.trans_le hR
  rw [(transfer_initial_unit_rows ell a B hRp s).1,(transfer_initial_unit_rows ell a B hRp s).2]
  exact hb R s hR hs

end RWZ.ExteriorMatchingEndpoint
