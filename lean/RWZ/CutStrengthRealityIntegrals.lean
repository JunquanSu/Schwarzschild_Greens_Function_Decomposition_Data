import RWZ.CutStrengthRealityInverse

namespace RWZ
open Set Filter MeasureTheory Complex ExteriorJost
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000

theorem cut_reality_kernel_conjugate (z : ℂ) (x u : ℝ) :
    complexHorizonKernel (conj z) x u = conj (complexHorizonKernel z x u) := by
  simp [complexHorizonKernel,←Complex.exp_conj,map_ofNat]

/-- Exact conjugacy of the ordered iterates, including their actual
integrals. No boundary-reality or continuation conclusion is a premise. -/
theorem cut_reality_term_conjugate (W : ℝ → ℂ) (z : ℂ) :
    ∀ n x, term (fun u => conj (W u)) (conj z) n x = conj (term W z n x) := by
  intro n
  induction n with
  | zero => intro x; simp [term]
  | succ n ih =>
    intro x
    simp only [term]
    rw [←integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by dsimp only; rw [cut_reality_kernel_conjugate,ih]; simp)

theorem cut_reality_envelope_conjugate {W : ℝ → ℂ} {z : ℂ}
    (hW : Integrable W) (hc : Continuous W) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (x : ℝ) :
    envelope (fun u => conj (W u)) (conj z) x = conj (envelope W z x) := by
  have hs := envelope_summable hz hz0 hW hc x
  unfold envelope
  rw [Complex.conj_tsum]
  exact tsum_congr (fun n => cut_reality_term_conjugate W z n x)

theorem cut_reality_flux_conjugate {W : ℝ → ℂ} {z : ℂ}
    (hW : Integrable W) (hc : Continuous W) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (x : ℝ) :
    flux (fun u => conj (W u)) (conj z) x = conj (flux W z x) := by
  unfold flux density
  simp only [cut_reality_envelope_conjugate hW hc hz hz0,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,←Complex.exp_conj]
  rw [←integral_conj]
  simp [←Complex.exp_conj,map_ofNat]

theorem cut_reality_wave_conjugate {W : ℝ → ℂ} {z : ℂ}
    (hW : Integrable W) (hc : Continuous W) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (x : ℝ) :
    wave (fun u => conj (W u)) (conj z) x = conj (wave W z x) := by
  simp only [wave,cut_reality_envelope_conjugate hW hc hz hz0]
  simp [←Complex.exp_conj,map_ofNat]

theorem cut_reality_wave_prime_conjugate {W : ℝ → ℂ} {z : ℂ}
    (hW : Integrable W) (hc : Continuous W) (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (x : ℝ) :
    wavePrime (fun u => conj (W u)) (conj z) x = conj (wavePrime W z x) := by
  simp only [wavePrime,cut_reality_envelope_conjugate hW hc hz hz0,cut_reality_flux_conjugate hW hc hz hz0]
  simp [←Complex.exp_conj,map_ofNat]

end RWZ
