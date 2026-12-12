import RWZ.ActualFiniteSpectralContourEdges

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory Finset
open scoped Topology BigOperators

noncomputable def bromwichIntegrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y ξ : ℝ) : ℂ :=
  Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*RetardedInverse.lineKernel p ell hell c hc ξ X Y

/-- The literal truncated inverse Bromwich integral. The path is
k=xi+i*c, xi increasing; dk=d xi and the factor is 1/(2pi). -/
noncomputable def finiteBromwich (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (R T X Y : ℝ) : ℂ :=
  (1/(2*Real.pi:ℂ))*(∫ ξ in -R..R, bromwichIntegrand p ell hell c hc T X Y ξ)

theorem bromwich_frequency (c ξ : ℝ) :
    -I*((ξ:ℂ)+(c:ℂ)*I)=RetardedInverse.lineS c ξ := by
  unfold RetardedInverse.lineS
  calc
    _ = (c:ℂ)*(-(I*I))-I*(ξ:ℂ) := by ring
    _ = _ := by simp

theorem actual_bromwich_integrand_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (c : ℝ) (hc : 0<c) (T X Y ξ : ℝ) :
    integrand p ell hell σ T X Y ((ξ:ℂ)+(c:ℂ)*I)=
      bromwichIntegrand p ell hell c hc T X Y ξ := by
  unfold integrand bromwichIntegrand RetardedInverse.lineKernel
  rw [bromwich_frequency]
  rw [bank_kernel_upper p ell hell σ (by simpa [RetardedInverse.lineS_re] using hc)]

theorem actual_bromwich_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y a b : ℝ) :
    IntervalIntegrable (bromwichIntegrand p ell hell c hc T X Y) volume a b := by
  have he : Continuous (fun ξ : ℝ => Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))) := by fun_prop
  exact (he.mul (RetardedInverse.actual_line_kernel_continuous p ell hell c hc X Y)).intervalIntegrable a b

/-- SAME Phase1 physical inverse integrand, with its complete exp(c*T)
factor. No free subtraction, source W, sign or i factor is dropped. -/
theorem actual_bromwich_phase (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y ξ : ℝ) :
    bromwichIntegrand p ell hell c hc T X Y ξ=
      Complex.exp ((c*T:ℝ):ℂ)*Complex.exp (-I*(ξ:ℂ)*(T:ℂ))*
        RetardedInverse.lineKernel p ell hell c hc ξ X Y := by
  unfold bromwichIntegrand
  rw [bromwich_frequency]
  have he : RetardedInverse.lineS c ξ*(T:ℂ)=(c*T:ℝ)+(-I*(ξ:ℂ)*(T:ℂ)) := by
    unfold RetardedInverse.lineS
    push_cast
    ring
  rw [he,Complex.exp_add]

/-- Pairing the two ACTUAL top half-edges gives exactly the connected
physical Bromwich segment, including its normalization. -/
theorem actual_paired_top_bromwich (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (R T X Y : ℝ) :
    hEdge (integrand p ell hell 1 T X Y) 1 0 R c+
      hEdge (integrand p ell hell (-1) T X Y) (-1) 0 R c=
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc R T X Y := by
  have hp : hEdge (integrand p ell hell 1 T X Y) 1 0 R c=
      ∫ ξ in (0:ℝ)..R, bromwichIntegrand p ell hell c hc T X Y ξ := by
    apply intervalIntegral.integral_congr
    intro ξ _
    simpa only [point,one_mul] using actual_bromwich_integrand_dictionary p ell hell 1 c hc T X Y ξ
  have hm : hEdge (integrand p ell hell (-1) T X Y) (-1) 0 R c=
      ∫ ξ in -R..(0:ℝ), bromwichIntegrand p ell hell c hc T X Y ξ := by
    calc
      _ = ∫ r in (0:ℝ)..R, bromwichIntegrand p ell hell c hc T X Y (-r) := by
        apply intervalIntegral.integral_congr
        intro r _
        simpa only [point,neg_one_mul,Complex.ofReal_neg] using
          actual_bromwich_integrand_dictionary p ell hell (-1) c hc T X Y (-r)
      _ = _ := by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg
          (f:=bromwichIntegrand p ell hell c hc T X Y) (a:=(0:ℝ)) (b:=R)
  rw [hp,hm]
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (actual_bromwich_integrable p ell hell c hc T X Y (-R) 0)
    (actual_bromwich_integrable p ell hell c hc T X Y 0 R)
  have hn : (2*Real.pi:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold finiteBromwich
  rw [add_comm, hj]
  field_simp

end RWZ.ActualFiniteSpectralContour
