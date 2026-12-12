import RWZ.ExteriorInverseCoordinates

namespace RWZ
open Real Complex Set Filter
open scoped Topology ComplexConjugate

theorem exterior_tortoise_real {r : ℝ} (hr : 1 < r) :
    exteriorComplexTortoise (r:ℂ) = (tortoise r:ℂ) := by
  unfold exteriorComplexTortoise tortoise
  rw [show (r:ℂ)-1 = ((r-1:ℝ):ℂ) by push_cast; rfl,
    ←Complex.ofReal_log (by linarith : 0 ≤ r-1),←Complex.ofReal_add]

theorem exterior_tortoise_real_unique {ρ : ℂ} {h : ℝ}
    (hslit : ρ-1 ∈ Complex.slitPlane) (he : exteriorComplexTortoise ρ = (h:ℂ)) :
    ρ = (exteriorRho h:ℂ) := by
  have him : ρ.im = 0 := exterior_tortoise_im_zero (by rw [he]; rfl)
  have hρ : ρ = (ρ.re:ℂ) := by apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im]; exact him
  have hr : 1 < ρ.re := by
    have hh := hslit
    change 0 < (ρ-1).re ∨ (ρ-1).im ≠ 0 at hh
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,him] at hh
    rcases hh with hh|hh
    · linarith
    · exact False.elim (hh rfl)
  have ht : tortoise ρ.re = h := by
    rw [hρ,exterior_tortoise_real hr] at he
    exact Complex.ofReal_injective he
  have heq : ρ.re = exteriorRho h := tortoise_strictMono.injOn hr (exterior_rho_gt_one h)
    (ht.trans (exterior_inverse h).symm)
  rw [hρ,heq]

theorem exterior_conj_slit {ρ : ℂ} (hslit : ρ-1 ∈ Complex.slitPlane) :
    conj ρ-1 ∈ Complex.slitPlane := by
  change 0 < (conj ρ-1).re ∨ (conj ρ-1).im ≠ 0
  change 0 < (ρ-1).re ∨ (ρ-1).im ≠ 0 at hslit
  simpa only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,sub_zero,neg_ne_zero] using hslit

theorem exterior_tortoise_conj {ρ : ℂ} (hslit : ρ-1 ∈ Complex.slitPlane) :
    exteriorComplexTortoise (conj ρ) = conj (exteriorComplexTortoise ρ) := by
  unfold exteriorComplexTortoise
  rw [show conj ρ-1 = conj (ρ-1) by simp,Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit)]
  simp only [map_add]

/-- Actual exterior branch on the whole right halfplane. The upper
construction, its conjugate and the original real inverse meet by the
proved unique principal-radial-Log inverse, not periodic Lambert resets. -/
noncomputable def exteriorComplexRho (X : ℂ) : ℂ :=
  if 0 < X.im then exteriorUpperRho X.re X.im
  else if X.im < 0 then conj (exteriorUpperRho X.re (-X.im))
  else (exteriorRho X.re:ℂ)

theorem exterior_complex_inverse (X : ℂ) (hX : 0 < X.re) :
    exteriorComplexRho X-1 ∈ Complex.slitPlane ∧ exteriorComplexTortoise (exteriorComplexRho X) = X := by
  by_cases hp : 0 < X.im
  · rw [exteriorComplexRho,if_pos hp]
    have hi := exterior_upper_inverse X.re X.im hX hp
    exact ⟨hi.1,hi.2.2.trans (Complex.re_add_im X)⟩
  · by_cases hn : X.im < 0
    · rw [exteriorComplexRho,if_neg hp,if_pos hn]
      have hi := exterior_upper_inverse X.re (-X.im) hX (neg_pos.mpr hn)
      refine ⟨exterior_conj_slit hi.1,?_⟩
      rw [exterior_tortoise_conj hi.1,hi.2.2]
      apply Complex.ext <;> simp
    · rw [exteriorComplexRho,if_neg hp,if_neg hn]
      have hz : X.im = 0 := by linarith
      refine ⟨?_,?_⟩
      · left
        simpa using (sub_pos.mpr (exterior_rho_gt_one X.re))
      · rw [exterior_tortoise_real (exterior_rho_gt_one X.re),exterior_inverse]
        exact Complex.ext rfl (by simpa using hz.symm)

theorem exterior_complex_unique (X ρ : ℂ) (hX : 0 < X.re)
    (hslit : ρ-1 ∈ Complex.slitPlane) (he : exteriorComplexTortoise ρ = X) :
    ρ = exteriorComplexRho X := by
  by_cases hp : 0 < X.im
  · rw [exteriorComplexRho,if_pos hp]
    exact exterior_upper_unique hX hp hslit (he.trans (Complex.re_add_im X).symm)
  · by_cases hn : X.im < 0
    · rw [exteriorComplexRho,if_neg hp,if_pos hn]
      have hconj : exteriorComplexTortoise (conj ρ) = (X.re:ℂ)+(-X.im:ℝ)*Complex.I := by
        rw [exterior_tortoise_conj hslit,he]
        apply Complex.ext <;> simp
      have hu := exterior_upper_unique hX (neg_pos.mpr hn) (exterior_conj_slit hslit) hconj
      have hh := congrArg conj hu
      have hc : conj (conj ρ) = ρ := by apply Complex.ext <;> simp
      simpa only [hc] using hh
    · rw [exteriorComplexRho,if_neg hp,if_neg hn]
      have hz : X.im = 0 := by linarith
      apply exterior_tortoise_real_unique hslit
      rw [he]
      exact Complex.ext rfl hz

theorem exterior_complex_real (x : ℝ) : exteriorComplexRho (x:ℂ) = (exteriorRho x:ℂ) := by
  simp [exteriorComplexRho]

end RWZ
