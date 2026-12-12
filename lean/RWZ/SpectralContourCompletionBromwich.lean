import RWZ.SpectralContourCompletionUpperCurves

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- The connected finite path -R -> -R+ic -> R+ic -> R.
The right vertical derivative is i with limits c DOWN TO zero. -/
noncomputable def connectedBromwich (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c R T X Y : ℝ) : ℂ :=
  (∫ y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 (-R) y))+
  (∫ x in -R..R,upperIntegrand p ell hell T X Y (point 1 x c))+
  (∫ y in c..(0:ℝ),I*upperIntegrand p ell hell T X Y (point 1 R y))

/-- The lowered path, with BOTH real pieces left-to-right and the
upper origin arc theta pi DOWN TO zero. No term is discarded. -/
noncomputable def loweredBromwich (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ε R T X Y : ℝ) : ℂ :=
  (∫ x in -R..-ε,upperIntegrand p ell hell T X Y (point 1 x 0))+
  (∫ θ in Real.pi..(0:ℝ),deriv (circleMap 0 ε) θ • upperIntegrand p ell hell T X Y (circleMap 0 ε θ))+
  (∫ x in ε..R,upperIntegrand p ell hell T X Y (point 1 x 0))

/-- Actual finite connected Bromwich deformation. All six pieces are
genuine Bochner integrals. Source W, real-axis continuation and the common
primitive are derived; no homotopy identity or endpoint deletion is input.
This is the full Green, not a mixed split origin-cancellation theorem. -/
theorem actual_connected_bromwich_lowering (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {c ε R : ℝ} (hc : 0<c) (hε : 0<ε) (hεR : ε<R) :
    IntervalIntegrable (fun y => I*upperIntegrand p ell hell T X Y (point 1 (-R) y)) volume 0 c ∧
    IntervalIntegrable (fun x => upperIntegrand p ell hell T X Y (point 1 x c)) volume (-R) R ∧
    IntervalIntegrable (fun y => I*upperIntegrand p ell hell T X Y (point 1 R y)) volume c 0 ∧
    IntervalIntegrable (fun x => upperIntegrand p ell hell T X Y (point 1 x 0)) volume (-R) (-ε) ∧
    IntervalIntegrable (fun θ => deriv (circleMap 0 ε) θ • upperIntegrand p ell hell T X Y (circleMap 0 ε θ)) volume Real.pi 0 ∧
    IntervalIntegrable (fun x => upperIntegrand p ell hell T X Y (point 1 x 0)) volume ε R ∧
    connectedBromwich p ell hell c R T X Y=loweredBromwich p ell hell ε R T X Y := by
  have hR : 0<R := hε.trans hεR
  obtain ⟨hL,hLeq⟩ := actual_upper_vertical_FTC p ell hell T X Y (-R) 0 c (neg_ne_zero.mpr hR.ne') le_rfl hc.le
  obtain ⟨hT,hTeq⟩ := actual_upper_horizontal_FTC p ell hell T X Y c (-R) R hc.le (by
    intro x _ he
    have hi := congrArg Complex.im he
    rw [(point_components 1 x c).2] at hi
    exact hc.ne' hi)
  obtain ⟨hD,hDeq⟩ := actual_upper_vertical_FTC p ell hell T X Y R c 0 hR.ne' hc.le le_rfl
  obtain ⟨hl,hleq⟩ := actual_upper_horizontal_FTC p ell hell T X Y 0 (-R) (-ε) le_rfl (by
    intro x hx he
    rw [uIcc_of_le (neg_le_neg hεR.le)] at hx
    have hr := congrArg Complex.re he
    simp only [(point_components 1 x 0).1,one_mul,Complex.zero_re] at hr
    linarith [hx.2])
  obtain ⟨hA,hAeq⟩ := actual_upper_origin_arc_FTC p ell hell T X Y hε
  obtain ⟨hr,hreq⟩ := actual_upper_horizontal_FTC p ell hell T X Y 0 ε R le_rfl (by
    intro x hx he
    rw [uIcc_of_le hεR.le] at hx
    have hre := congrArg Complex.re he
    simp only [(point_components 1 x 0).1,one_mul,Complex.zero_re] at hre
    linarith [hx.1])
  refine ⟨hL,hT,hD,hl,hA,hr,?_⟩
  unfold connectedBromwich loweredBromwich
  rw [hLeq,hTeq,hDeq,hleq,hAeq,hreq]
  simp only [point,one_mul,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_neg]
  ring

/-- Exact trace of the canonical finite inverse integral and its
finite end segments. The Fourier factor 1/(2pi) is not hidden in an arc.
No large-radius limit has yet removed either vertical segment. -/
theorem actual_connected_bromwich_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (c : ℝ) (hc : 0<c) (R : ℝ) :
    connectedBromwich p ell hell c R T X Y=
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc R T X Y+
      (∫ y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 (-R) y))+
      (∫ y in c..(0:ℝ),I*upperIntegrand p ell hell T X Y (point 1 R y)) := by
  have htop : (∫ x in -R..R,upperIntegrand p ell hell T X Y (point 1 x c))=
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc R T X Y := by
    have he : (∫ x in -R..R,upperIntegrand p ell hell T X Y (point 1 x c))=
        ∫ x in -R..R,bromwichIntegrand p ell hell c hc T X Y x := by
      apply intervalIntegral.integral_congr
      intro x _
      change upperIntegrand p ell hell T X Y (point 1 x c)=bromwichIntegrand p ell hell c hc T X Y x
      rw [actual_upper_integrand_eq p ell hell T X Y (by simpa only [(point_components 1 x c).2] using hc)]
      simpa only [point,one_mul] using actual_bromwich_integrand_dictionary p ell hell 1 c hc T X Y x
    rw [he]
    unfold finiteBromwich
    have hn : (2*Real.pi:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hn]
  unfold connectedBromwich
  rw [htop]
  ring

end RWZ.SpectralContourCompletion
