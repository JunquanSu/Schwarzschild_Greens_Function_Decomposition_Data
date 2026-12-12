import RWZ.SpectralContourCompletionLeftResidue
import RWZ.SpectralContourRefinementOriginBoundWindow

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

/-- An actual upper meromorphic EXTENSION. The coefficient-defined
physical reflected function is separately identified on its true banks. -/
noncomputable def leftReflectedGerm (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ :=
  upperIntegrand p ell hell T X Y k-leftDirectIntegrand p ell hell T X Y k

noncomputable def leftReflectedIntegrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*ReflectedLowerContours.leftKernel p ell hell σ (-I*k) X Y

/-- True coefficient-defined physical identification. All UHP source-W
guards follow from the actual energy theorem, without a mass cutoff. -/
theorem actual_left_reflected_germ_eq (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {k : ℂ}
    (hi : 0<k.im) (hd : 0≤σ*k.re)
    (hn : HorizonNonresonant (-I*k)) (hm : HorizonNonresonant (-(-I*k))) :
    leftReflectedIntegrand p ell hell σ T X Y k=leftReflectedGerm p ell hell T X Y k := by
  have hk0 : k≠0 := by intro he;rw [he] at hi;simp at hi
  have hs0 : -I*k≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk0
  have hD : (damping (-I*k) σ).re=σ*k.re := by
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
    ring
  have hW := ContinuedUP.fullW_closed_nonzero p ell hell hσ
    (by simpa using hi.le) hs0 (by rw [hD];exact hd)
  have hsplit := ReflectedLowerContours.left_eq_full_sub_direct p ell hell σ hs0 hn hm hW X Y
  have hU : upperIntegrand p ell hell T X Y k=integrand p ell hell σ T X Y k :=
    (actual_upper_integrand_eq p ell hell T X Y hi).trans
      (actual_integrand_upper_same p ell hell 1 σ T X Y hi)
  have hF : upperIntegrand p ell hell T X Y k=
      Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ (-I*k) X Y := by
    rw [hU]
    unfold integrand
    rw [SpectralContourRefinement.actual_closed_bank_kernel p ell hell hσ hk0 hd]
  unfold leftReflectedIntegrand leftReflectedGerm leftDirectIntegrand
  rw [hsplit,hF]
  ring

theorem actual_left_reflected_upper_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hi : 0<k.im) :
    MeromorphicAt (leftReflectedGerm p ell hell T X Y) k := by
  have hk : k≠0 := by intro he;rw [he] at hi;simp at hi
  exact (actual_upper_boundary_analytic p ell hell T X Y hi.le hk).meromorphicAt.sub
    (actual_left_direct_meromorphic p ell hell T X Y k)

/-- EVERY upper lattice coefficient of the genuine physical extension,
including all low N and exceptional frequency zeros, is opposite direct.
The raw assigned physical center is not substituted for this germ. -/
theorem actual_left_reflected_upper_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (N : ℕ) (hN : 0<N) :
    Tendsto (fun k : ℂ=>(k-leftPole 1 N)*leftReflectedGerm p ell hell T X Y k)
      (𝓝[≠] (leftPole 1 N))
      (𝓝 (-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))) := by
  have hi : 0<(leftPole 1 N).im := by
    simp only [leftPole,Complex.ofReal_one,one_mul,mul_im,I_re,I_im,
      zero_mul,one_mul,zero_add,Complex.div_ofNat_re,Complex.natCast_re]
    exact_mod_cast (half_pos (show (0:ℝ)<(N:ℝ) by exact_mod_cast hN))
  have hk : leftPole 1 N≠0 := by intro he;rw [he] at hi;simp at hi
  have hF := (actual_upper_boundary_analytic p ell hell T X Y hi.le hk).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={leftPole 1 N}ᶜ))
  have hid : Tendsto (fun k : ℂ=>k-leftPole 1 N) (𝓝[≠] (leftPole 1 N)) (𝓝 0) := by
    have hi0 : Tendsto (fun k : ℂ=>k) (𝓝[≠] (leftPole 1 N)) (𝓝 (leftPole 1 N)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hi0.sub_const (leftPole 1 N)
  have hzero := hid.mul hF
  simp only [zero_mul] at hzero
  have ht := hzero.sub (actual_left_direct_lattice_residues p ell hell T X Y N hN).1
  simp only [zero_sub] at ht
  exact ht.congr' (Eventually.of_forall (fun k=>by unfold leftReflectedGerm;ring))

end RWZ.SpectralContourCompletion
