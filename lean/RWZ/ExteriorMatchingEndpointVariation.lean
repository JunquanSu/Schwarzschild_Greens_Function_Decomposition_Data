import RWZ.ExteriorMatchingEndpointModeBounds

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Both actual variation errors are LINEAR in the actual potential
mass. The free coefficient enters only through |Re k|, not |k|. -/
theorem reciprocal_mode_error {k E : ℂ} {w q p : ℝ → ℂ} {a B T M D ε : ℝ}
    (hE0 : E ≠ 0) (hw : Continuous w)
    (hq : ∀ t, HasDerivAt q (k*p t) t) (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hk : |k.re| ≤ a)
    (hT : 0 ≤ T) (hTB : T ≤ B) (hqM : ∀ u ∈ Icc 0 T, ‖q u‖ ≤ M) (hE : ‖E⁻¹‖ ≤ D)
    (hseedq : ‖q 0/E-1‖ ≤ ε) (hseedp : ‖p 0/E-1‖ ≤ ε) :
    let J := Real.exp (a*B)*M*D/2
    let m := ∫ u in (0:ℝ)..T, ‖w u‖
    ‖q T/(E*Complex.exp (k*(T:ℂ)))-1‖ ≤ (1+Real.exp (2*a*B))*(ε+J*m) ∧
    ‖p T/(E*Complex.exp (k*(T:ℂ)))-1‖ ≤ (1+Real.exp (2*a*B))*(ε+J*m) := by
  let J := Real.exp (a*B)*M*D/2
  let m := ∫ u in (0:ℝ)..T, ‖w u‖
  let A := plusMode k q p T/(2*E)-1
  let C := minusMode k q p T/(2*E)
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  have hkneg : |(-k).re| ≤ a := by simpa using hk
  have hplus := scaled_mode_source_bound hE0 hw hqc ha hM hD hkneg hT hTB hqM hE
  have hminus := scaled_mode_source_bound hE0 hw hqc ha hM hD hk hT hTB hqM hE
  have hinit := averaged_unit_errors hseedq hseedp
  have hA : ‖A‖ ≤ ε+J*m := by
    have he : A = ((q 0/E+p 0/E)/2-1)+
        (∫ u in (0:ℝ)..T, Complex.exp (-k*(u:ℂ))*w u*q u/(2*E)) := by
      dsimp [A]
      rw [plus_mode_integral hw hq hp,add_div,intervalIntegral.integral_div]
      ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hinit.1 hplus)
  have hC : ‖C‖ ≤ ε+J*m := by
    have he : C = (q 0/E-p 0/E)/2-
        (∫ u in (0:ℝ)..T, Complex.exp (k*(u:ℂ))*w u*q u/(2*E)) := by
      dsimp [C]
      rw [minus_mode_integral hw hq hp,sub_div,intervalIntegral.integral_div]
      ring
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hinit.2 hminus)
  have hk2 : |(-2*k).re| ≤ 2*a := by
    have hm := mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)
    simpa [Complex.mul_re,abs_mul] using hm
  have hfree := free_phase_bound (by positivity : 0 ≤ 2*a) hk2 hT hTB
  have hCm : ‖Complex.exp (-2*k*(T:ℂ))*C‖ ≤ Real.exp (2*a*B)*(ε+J*m) := by
    rw [norm_mul]
    exact mul_le_mul hfree hC (norm_nonneg C) (Real.exp_pos _).le
  have hre := reciprocal_mode_reconstruction k E q p T hE0
  dsimp only
  constructor
  · rw [hre.1]
    rw [mul_div_assoc]
    change ‖A+Complex.exp (-2*k*(T:ℂ))*C‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add hA hCm).trans_eq (by ring))
  · rw [hre.2]
    rw [mul_div_assoc]
    change ‖A-Complex.exp (-2*k*(T:ℂ))*C‖ ≤ _
    exact (norm_sub_le _ _).trans ((add_le_add hA hCm).trans_eq (by ring))

end RWZ.ExteriorMatchingEndpoint
