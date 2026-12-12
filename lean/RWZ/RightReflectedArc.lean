import RWZ.RightReflectedArcIntegral

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def rightReflectedArcAnchor (T X Y : ℝ) : ℝ :=
  min (min X Y) ((X+Y-T)/2)/2

/-- Explicit anchor, with no fit or assumed matching radius. -/
theorem right_reflected_arc_anchor (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y) :
    0 < rightReflectedArcAnchor T X Y ∧ rightReflectedArcAnchor T X Y < X ∧
      rightReflectedArcAnchor T X Y < Y ∧ 0 < X+Y-T-2*rightReflectedArcAnchor T X Y := by
  let m := min (min X Y) ((X+Y-T)/2)
  have hm : 0 < m := lt_min (lt_min hX hY) (by linarith)
  have hmX : m ≤ X := (min_le_left _ _).trans (min_le_left _ _)
  have hmY : m ≤ Y := (min_le_left _ _).trans (min_le_right _ _)
  have hmT : m ≤ (X+Y-T)/2 := min_le_right _ _
  change 0<m/2 ∧ m/2<X ∧ m/2<Y ∧ 0<X+Y-T-2*(m/2)
  constructor
  · positivity
  · exact ⟨by linarith,by linarith,by linarith⟩

/-- ACTUAL upper reflected component: both complex and absolute arc
integrals vanish for every strict T<X+Y. All physical bounds and radius
thresholds are discharged; the anchor depends only on this geometry. -/
theorem right_reflected_arc_upper_limits (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightReflectedArcDensity p ell hell j T X Y θ)
      atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, ‖rightReflectedArcDensity p ell hell j T X Y θ‖)
      atTop (𝓝 0) := by
  let a := rightReflectedArcAnchor T X Y
  have ha := right_reflected_arc_anchor T X Y hX hY hT
  let δ := X+Y-T-2*a
  have hδ : 0 < δ := ha.2.2.2
  obtain ⟨R0,C,hR0,hC,hb⟩ := right_reflected_arc_density_bound p ell hell T X Y a hX hY ha.1
  obtain ⟨Ri,hRi,hi⟩ := right_reflected_arc_density_integrable p ell hell X Y hX hY
  have hlarge : ∀ᶠ j : ℕ in atTop, R0 ≤ goodRadius j ∧ Ri ≤ goodRadius j :=
    (good_radius_atTop.eventually_ge_atTop R0).and (good_radius_atTop.eventually_ge_atTop Ri)
  have hz : Tendsto (fun j => C*(Real.pi/(δ*goodRadius j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((good_radius_atTop.const_mul_atTop hδ).const_div_atTop Real.pi).const_mul C
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hz
    filter_upwards [hlarge] with j hj
    exact arc_integral_bound hC (mul_pos hδ (good_radius_positive j)) (hi j hj.2 T) (hb j hj.1)
  · apply squeeze_zero' (Eventually.of_forall (fun _ =>
      integral_nonneg_of_forall pi_pos.le (fun _ => norm_nonneg _))) _ hz
    filter_upwards [hlarge] with j hj
    calc
      _ ≤ ∫ θ in (0:ℝ)..Real.pi, C*Real.exp (-(δ*goodRadius j)*Real.sin θ) := by
        apply integral_mono_on pi_pos.le (hi j hj.2 T).norm
          (by apply Continuous.intervalIntegrable; fun_prop)
        exact hb j hj.1
      _ = C*(∫ θ in (0:ℝ)..Real.pi, Real.exp (-(δ*goodRadius j)*Real.sin θ)) := integral_const_mul _ _
      _ ≤ C*(Real.pi/(δ*goodRadius j)) := mul_le_mul_of_nonneg_left
        (jordan_bound _ (mul_pos hδ (good_radius_positive j))) hC

theorem right_reflected_arc_upper_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, rightReflectedArcDensity p ell hell j T X Y θ)
      atTop (𝓝 0) := (right_reflected_arc_upper_limits p ell hell T X Y hX hY hT).1

theorem right_reflected_arc_upper_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..Real.pi, ‖rightReflectedArcDensity p ell hell j T X Y θ‖)
      atTop (𝓝 0) := (right_reflected_arc_upper_limits p ell hell T X Y hX hY hT).2

end RWZ
