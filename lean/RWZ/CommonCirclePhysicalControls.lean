import RWZ.CommonCirclePhysicalArc

namespace RWZ
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

/-- Source+1 is proved on the actual lower contours, using the derived
nonzero W. A quotient totalized at zero is not sufficient for this claim. -/
theorem actual_RWZ_lower_circle_source (p : Parity) (ell : ℕ) (hell : 2≤ell) (Y : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → ‖k‖=goodRadius n →
      derivWithin (fun X=>ContinuedUP.green p ell hell σ (-Complex.I*k) X Y) (Ici Y) Y-
        derivWithin (fun X=>ContinuedUP.green p ell hell σ (-Complex.I*k) X Y) (Iic Y) Y=1 := by
  obtain ⟨_C,_hC,hb⟩ := actual_RWZ_full_green_lower_circles p ell hell
  filter_upwards [hb] with n hn
  intro σ k hσ him hd hkn
  exact ContinuedUP.green_source_jump p ell hell σ (-Complex.I*k)
    (hn σ k hσ him hd hkn 0 Y).1 Y

theorem common_circle_actual_Z7_strict_arc :
    Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi,
      ‖fullLowerDensity .polar 7 (by decide) n 8 (-3) 2 θ‖) atTop (𝓝 0) :=
  (actual_RWZ_full_lower_arc_vanishes .polar 7 (by decide) 8 (-3) 2 (by norm_num)).1

theorem common_circle_actual_RW2_strict_arc :
    Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi,
      fullLowerDensity .axial 2 (by decide) n 8 3 2 θ) atTop (𝓝 0) :=
  (actual_RWZ_full_lower_arc_vanishes .axial 2 (by decide) 8 3 2 (by norm_num)).2

theorem common_circle_equality_not_strict : ¬ |(-3:ℝ)|+|2|<5 := by norm_num

theorem common_circle_free_clockwise_sign (k : ℂ) (hk : k≠0) :
    (1/(2*Complex.I*k))*(-Complex.I*k)=(-1/2:ℂ) := by
  field_simp [hk,Complex.I_ne_zero]
  ring

theorem common_circle_wrong_clockwise_sign_rejected :
    (1/(2*Complex.I*(1:ℂ)))*(-Complex.I*(1:ℂ))≠(1/2:ℂ) := by norm_num [Complex.div_re,Complex.div_im,Complex.ext_iff]

end RWZ
