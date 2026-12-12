import RWZ.SpectralContourCompletionLeftPhysicalResidue

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

noncomputable def leftFinitePoles (η : ℝ) (m : ℕ) : Finset ℂ := by
  classical
  exact (Finset.Icc 1 m).image (leftPole η)

theorem left_nonresonant_failure {s : ℂ} (hn : ¬HorizonNonresonant s) :
    ∃N : ℕ,0<N ∧ s= -(N:ℂ)/2 := by
  classical
  unfold HorizonNonresonant at hn
  push_neg at hn
  obtain ⟨N,hN,he⟩ := hn
  exact ⟨N,hN,by linear_combination (1/2:ℂ)*he⟩

theorem left_direct_resonance_lower {k : ℂ} (hn : ¬HorizonNonresonant (-I*k)) :
    ∃N : ℕ,0<N ∧ k=leftPole (-1) N := by
  obtain ⟨N,hN,he⟩ := left_nonresonant_failure hn
  refine ⟨N,hN,?_⟩
  have hh := congrArg (fun s : ℂ=>I*s) he
  simpa only [leftPole,←mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul,
    Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using hh

theorem left_direct_resonance_upper {k : ℂ} (hn : ¬HorizonNonresonant (-(-I*k))) :
    ∃N : ℕ,0<N ∧ k=leftPole 1 N := by
  have he : -(-I*k)= -I*(-k) := by ring
  rw [he] at hn
  obtain ⟨N,hN,heq⟩ := left_direct_resonance_lower hn
  refine ⟨N,hN,?_⟩
  have hh := congrArg (fun z : ℂ=> -z) heq
  have hsign : -leftPole (-1) N=leftPole 1 N := by unfold leftPole;push_cast;ring
  simpa only [neg_neg,hsign] using hh

theorem left_lattice_upper_index {m N : ℕ} (h : (leftPole 1 N).im≤goodRadius m) : N≤m := by
  rw [(left_pole_coordinates 1 N).2] at h
  by_contra hn
  have hh : (m:ℝ)+1≤(N:ℝ) := by exact_mod_cast (show m+1≤N by omega)
  unfold goodRadius at h
  linarith

theorem left_lattice_lower_index {m N : ℕ} (h : -goodRadius m≤(leftPole (-1) N).im) : N≤m := by
  rw [(left_pole_coordinates (-1) N).2] at h
  by_contra hn
  have hh : (m:ℝ)+1≤(N:ℝ) := by exact_mod_cast (show m+1≤N by omega)
  unfold goodRadius at h
  linarith

/-- All possible direct singularities inside the finite lower rectangle
are its actual listed horizon lattice. Source zero is handled by the
separate common indentation, not removed from this geometric hypothesis. -/
theorem actual_left_lower_off_lattice_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {k : ℂ} (hk0 : k≠0)
    (hb : -goodRadius m≤k.im) (ht : k.im≤0) (hF : k∉leftFinitePoles (-1) m) :
    AnalyticAt ℂ (leftDirectIntegrand p ell hell T X Y) k := by
  classical
  have hn : HorizonNonresonant (-I*k) := by
    by_contra hbad
    obtain ⟨N,hN,heq⟩ := left_direct_resonance_lower hbad
    have hNm := left_lattice_lower_index (heq ▸ hb)
    exact hF (Finset.mem_image.mpr ⟨N,Finset.mem_Icc.mpr ⟨hN,hNm⟩,heq.symm⟩)
  have hm : HorizonNonresonant (-(-I*k)) := by
    by_contra hbad
    obtain ⟨N,hN,heq⟩ := left_direct_resonance_upper hbad
    have hh : 0<(leftPole 1 N).im := by
      rw [(left_pole_coordinates 1 N).2]
      simpa only [one_mul] using half_pos (show (0:ℝ)<(N:ℝ) by exact_mod_cast hN)
    exact (not_lt_of_ge ht) (heq ▸ hh)
  have hA := left_direct_s_analytic (horizonArcExpansion p ell hell) X Y
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk0) hn hm
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ=>Complex.exp (-I*z*(T:ℂ))) k).mul
    (hA.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ=> -I*z) k))

theorem actual_left_upper_off_lattice_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) {k : ℂ} (hk0 : k≠0)
    (hb : 0≤k.im) (ht : k.im≤goodRadius m) (hF : k∉leftFinitePoles 1 m) :
    AnalyticAt ℂ (leftReflectedGerm p ell hell T X Y) k := by
  classical
  have hn : HorizonNonresonant (-I*k) := by
    by_contra hbad
    obtain ⟨N,hN,heq⟩ := left_direct_resonance_lower hbad
    rw [heq,(left_pole_coordinates (-1) N).2] at hb
    have hh : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
    linarith
  have hm : HorizonNonresonant (-(-I*k)) := by
    by_contra hbad
    obtain ⟨N,hN,heq⟩ := left_direct_resonance_upper hbad
    have hNm := left_lattice_upper_index (heq ▸ ht)
    exact hF (Finset.mem_image.mpr ⟨N,Finset.mem_Icc.mpr ⟨hN,hNm⟩,heq.symm⟩)
  have hA := left_direct_s_analytic (horizonArcExpansion p ell hell) X Y
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk0) hn hm
  have hD : AnalyticAt ℂ (leftDirectIntegrand p ell hell T X Y) k :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ=>Complex.exp (-I*z*(T:ℂ))) k).mul
      (hA.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ=> -I*z) k))
  exact (actual_upper_boundary_analytic p ell hell T X Y hb hk0).sub hD

end RWZ.SpectralContourCompletion
