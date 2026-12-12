import RWZ.SpectralContourRefinementLeftContact

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex
open scoped Topology

noncomputable def weightedDirectS (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*(T:ℂ))*horizonDirectSplit (horizonArcExpansion p ell hell) s X Y

/-- Literal k=i*s weighted-kernel dictionary, with no residue or inverse
normalization silently absorbed. -/
theorem actual_weighted_k_s_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (s : ℂ) :
    HorizonOriginDirect.weightedDirectK p ell hell T X Y (I*s)=weightedDirectS p ell hell T X Y s := by
  have he : -I*(I*s)=s := by rw [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  simp only [HorizonOriginDirect.weightedDirectK,horizonDirectSplitK,he,weightedDirectS]

private theorem s_numerator_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {s : ℂ} (hs : s≠0) :
    s*weightedDirectS p ell hell T X Y s= -I*HorizonOriginDirect.numeratorK p ell hell T X Y (I*s) := by
  have hn := HorizonOriginDirect.actual_numerator_identity p ell hell T X Y (mul_ne_zero I_ne_zero hs)
  rw [actual_weighted_k_s_dictionary] at hn
  rw [hn]
  calc
    _ = -(I*I)*(s*weightedDirectS p ell hell T X Y s) := by simp
    _ = _ := by ring

/-- Actual s-plane residue is -P/2. This is a punctured weighted-kernel
limit, and is separate from the RAW mixed arc +P/2. -/
theorem actual_direct_s_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun s : ℂ=>s*weightedDirectS p ell hell T X Y s) (𝓝[≠] 0)
      (𝓝 (-HorizonOriginDirect.sourceProduct p ell X Y/2)) := by
  have hc : ContinuousAt (fun s : ℂ=>HorizonOriginDirect.numeratorK p ell hell T X Y (I*s)) 0 :=
    (HorizonOriginDirect.actual_numerator_analytic p ell hell T X Y).continuousAt.comp_of_eq
      (f:=fun s : ℂ=>I*s) (by fun_prop : ContinuousAt (fun s : ℂ=>I*s) 0) (by simp)
  have ht := (hc.const_mul (-I)).mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  have he : -I*HorizonOriginDirect.numeratorK p ell hell T X Y 0=
      -HorizonOriginDirect.sourceProduct p ell X Y/2 := by
    rw [HorizonOriginDirect.actual_numerator_at_zero]
    ring_nf
    simp
    ring
  simp only [mul_zero] at ht
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (s_numerator_identity p ell hell T X Y hs).symm

/-- Actual k-plane residue equals i times the actual s-residue. -/
theorem actual_direct_k_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun k : ℂ=>k*HorizonOriginDirect.weightedDirectK p ell hell T X Y k) (𝓝[≠] 0)
      (𝓝 (I*(-HorizonOriginDirect.sourceProduct p ell X Y/2))) := by
  have h := HorizonOriginDirect.actual_direct_residue p ell hell T X Y
  have he : -I/2*HorizonOriginDirect.sourceProduct p ell X Y=I*(-HorizonOriginDirect.sourceProduct p ell X Y/2) := by ring
  rw [he] at h
  exact h

/-- This is ONLY the scalar clockwise inverse factor -i applied to Res_k;
it does not assert a full time-domain contour identity. -/
theorem actual_clockwise_residue_scalar (p : Parity) (ell : ℕ) (X Y : ℝ) :
    (-I)*(I*(-HorizonOriginDirect.sourceProduct p ell X Y/2))=
      -HorizonOriginDirect.sourceProduct p ell X Y/2 := by
  rw [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

/-- NEGATING the RAW mixed indentation gives the same scalar as
clockwise (-i)*Res_k. The external minus must come from the independently
proved global finite Cauchy solving identity, not from this local theorem. -/
theorem actual_neg_raw_clockwise_scalar_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun r : ℝ=> -rawMixedIndentation p ell hell T X Y r) (𝓝[>] 0)
      (𝓝 ((-I)*(I*(-HorizonOriginDirect.sourceProduct p ell X Y/2)))) := by
  rw [actual_clockwise_residue_scalar]
  simpa only [neg_div] using (actual_raw_mixed_contact p ell hell T X Y).neg

end RWZ.SpectralContourRefinement.LeftContact
