import RWZ.ExteriorMatchingEndpointRate

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex
open scoped Topology

/-- The physical endpoint geometry is fixed throughout each frequency
disk. The actual normalized endpoint family is holomorphic beyond its
entire closed disk, not just on the physical vertical halfplane. -/
theorem endpoint_family_analytic (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) :
    AnalyticOnNhd ℂ (endpointFamily ell a R B) (closedBall (-(R:ℂ)) a) := by
  have hh := (ExteriorCollar.collar_tilt_control ha hR).2.2.2.1
  have hd := ExteriorCollar.descent_parameter_holomorphic .axial ell hell hh
    (ExteriorCollar.collar_disk_admissible ha hR hB.le (Or.inl rfl)) (matchingTime R B)
  have hnorm : DifferentiableOn ℂ (endpointFamily ell a R B)
      (ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1) := by
    unfold endpointFamily actualState
    exact (by fun_prop : DifferentiableOn ℂ (fun s => Complex.exp (s*matchingPoint R)) _).smul hd.differentiableOn
  have he := hnorm.analyticOnNhd (ExteriorCollar.damping_domain_open _ _)
  apply he.mono
  intro s hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hn)

/-- Physical strict-bank overlap (and its nonzero closed boundary).
Outside that vertical damping halfplane the SAME constructed tilted
continuation is used, with the independent whole-disk Rate theorem. -/
theorem endpoint_family_physical_bank (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} {s : ℂ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : max ExteriorCollar.farHeight (Real.pi+2) < B)
    (hs : ‖s+(R:ℂ)‖ ≤ a) (hd0 : 0 ≤ (ExteriorJost.damping s 1).re) :
    (endpointFamily ell a R B s).1 =
      ExteriorJost.outgoingJost .axial ell (1/R) 1 s (Real.pi+gap R)/
        Complex.exp (-s*matchingPoint R) ∧
    (endpointFamily ell a R B s).2 =
      ExteriorJost.outgoingPrime .axial ell (1/R) 1 s (Real.pi+gap R)/
        (-s*Complex.exp (-s*matchingPoint R)) := by
  obtain ⟨_,_,heta,hh,hh1⟩ := ExteriorCollar.collar_tilt_control ha hR
  have hBfar : ExteriorCollar.farHeight < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hBpi : Real.pi+1 ≤ B := by have h := lt_of_le_of_lt (le_max_right _ _) hB; linarith
  have hR1 : 1 ≤ R := by linarith
  have hT := (matching_time_control hR1 hBpi).1
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hsd : s ∈ ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hs)
  have he := ExteriorCollar.descent_physical_closed_bank .axial ell hell hh hh1 hBfar heta (Or.inl rfl)
    hsd hs0 hd0 hT
  have hx : exteriorRayPoint (1/R) 0 1 (Real.pi+gap R) = matchingPoint R := by
    unfold exteriorRayPoint matchingPoint
    push_cast
    ring
  rw [ExteriorCollar.verticalState,matching_descent_point] at he
  have hv := ExteriorJost.spatial_jost_ray .axial ell (1/R) 1 (Real.pi+gap R) s
  rw [hx] at hv
  have hp := (ExteriorJost.spatial_jost_derivative_ray .axial ell hell hh (Or.inl rfl) hs0 hd0 (Real.pi+gap R)).deriv
  rw [hx] at hp
  simp only [endpointFamily,actualState,he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hv,hp]
  have hphase : Complex.exp (-s*matchingPoint R) = (Complex.exp (s*matchingPoint R))⁻¹ := by
    rw [show -s*matchingPoint R = -(s*matchingPoint R) by ring,Complex.exp_neg]
  rw [hphase]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  constructor <;> ring

end RWZ.ExteriorMatchingEndpoint
