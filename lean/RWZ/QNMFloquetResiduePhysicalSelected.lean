import RWZ.QNMFloquetResiduePhysicalResidue
import RWZ.PhysicalQNMPairedConjugate

namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- Actual physical content; this proposition is PRODUCED below from the
frozen actual simple-root theorem, not assumed by the selected suffix. -/
structure RootDictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ h : ℝ) (z : ℂ) : Prop where
  actual_bank : z∈rayDampingDomain σ
  frequency_nonzero : z≠0
  actual_kappa_analytic : AnalyticAt ℂ (kappa p ell σ h) z
  actual_incidence_zero : PhysicalIncidence.Ainc p ell hell σ z=0
  actual_incidence_simple : deriv (PhysicalIncidence.Ainc p ell hell σ) z≠0
  actual_kappa_zero : kappa p ell σ h z=0
  actual_kappa_simple : deriv (kappa p ell σ h) z≠0
  reflection_reciprocal : coefficient p ell hell σ h z*PhysicalIncidence.Aref p ell hell σ z=1
  derivative_dictionary : deriv (kappa p ell σ h) z=gap z*coefficient p ell hell σ h z*
    deriv (PhysicalIncidence.Ainc p ell hell σ) z
  s_residue : ∀ X Y : ℝ, Tendsto (fun s : ℂ => (s-z)*ContinuedUP.green p ell hell σ s X Y)
    (𝓝[≠] z) (𝓝 (residue p ell σ h z X Y))
  k_residue : ∀ X Y : ℝ, Tendsto
    (fun k : ℂ => (k-Complex.I*z)*ContinuedUP.green p ell hell σ (-Complex.I*k) X Y)
    (𝓝[≠] (Complex.I*z)) (𝓝 (Complex.I*residue p ell σ h z X Y))
  source_jump : ∀ Y : ℝ, ∀ᶠ s : ℂ in 𝓝[≠] z,
    derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Iic Y) Y=1

theorem actual_simple_root_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (hs : z∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ z=0)
    (hd : deriv (PhysicalIncidence.Ainc p ell hell σ) z≠0) :
    RootDictionary p ell hell σ h z := by
  have hk := simple_monodromy_zero p ell hell hσ hs h hh hz hd
  have hwz := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ
    ((ContinuedUP.strict_subset_closed σ) hs).2).mp hz
  have hwd : deriv (ContinuedUP.fullW p ell hell σ) z≠0 := by
    rw [source_derivative p ell hell hσ hs hz]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((ContinuedUP.strict_subset_closed σ) hs).2) hd
  exact ⟨hs,((ContinuedUP.strict_subset_closed σ) hs).2,kappa_analytic p ell hell hσ h hh hs,hz,hd,
    hk.1,hk.2,root_reciprocal p ell hell hσ hs h hh hz,kappa_derivative p ell hell hσ hs h hh hz,
    physical_green_s_residue p ell hell hσ hs h hh hz hd,
    physical_green_k_residue p ell hell hσ hs h hh hz hd,
    source_near_simple_zero p ell hell hσ hs hwz hwd⟩

theorem selected_plus_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (h : ℝ) (hh : 0<h) :
    RootDictionary .axial ell hell 1 h (sPole ell hell n) :=
  actual_simple_root_dictionary .axial ell hell (Or.inl rfl)
    (center_disk_plus_bank n _ hf.mem_disk).2.2.1 h hh hf.incidence_zero hf.incidence_simple

theorem selected_minus_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (h : ℝ) (hh : 0<h) :
    RootDictionary .axial ell hell (-1) h (conj (sPole ell hell n)) := by
  have hm := PhysicalQNMPaired.actual_opposite_simple_zero ell hell n hf
  have hb : conj (sPole ell hell n)∈rayDampingDomain (-1) := by
    simpa [rayDampingDomain,damping,speed,Complex.mul_re] using neg_pos.mpr hf.plus_bank
  exact actual_simple_root_dictionary .axial ell hell (Or.inr rfl) hb h hh hm.1 hm.2

/-- Final actual selected suffix. Neither root simplicity, bank selection,
matching, kappa equality nor kappa' nonvanishing is a caller premise. Every
finite source/observer pair, including the diagonal, is covered. -/
theorem actual_selected_both_banks (ell : ℕ) (hell : 2≤ell) (h : ℝ) (hh : 0<h) :
    ∃ N0 : ℕ,∀ n : ℕ,N0≤n →
      RootDictionary .axial ell hell 1 h (sPole ell hell n) ∧
      RootDictionary .axial ell hell (-1) h (conj (sPole ell hell n)) := by
  obtain ⟨N0,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun n hn => ⟨selected_plus_dictionary ell hell n (hroots n hn) h hh,
    selected_minus_dictionary ell hell n (hroots n hn) h hh⟩⟩

end RWZ.QNMFloquetResiduePhysical
