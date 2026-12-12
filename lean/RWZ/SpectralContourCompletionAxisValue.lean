import RWZ.SpectralContourCompletionCutFinite
import RWZ.SpectralAxisNamedPhysical

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement SpectralAxisBlock
open scoped Topology Interval BigOperators

noncomputable def actualASWeightedCoefficient (p : Parity) (ell : ℕ) (T X Y : ℝ) : ℂ :=
  I*Complex.exp (-(darbouxGamma (multipoleL ell):ℂ)*(T:ℂ))*asResidueS p ell X Y

/-- Per-center actual physical window and exact coefficient. All raw
ordinary/lattice candidates have coefficient0 except the retained AS
point; no claimed equivalence between raw assigned values and fillings. -/
theorem actual_named_axis_point_value {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) {k : ℂ}
    (hk : k∈retainedAxisPoints P) :
    ∃ δ : ℝ,0<δ ∧ ∀ {η : ℝ} (Q : Refinement P η),Q.h<δ →
      namedPoleCycle P Q.n k p T X Y=
        (2*Real.pi:ℂ)*I*(if k=cutPoint (darbouxGamma (multipoleL ell)) then
          actualASWeightedCoefficient p ell T X Y else 0)+I*actualAxisGapCut Q p T X Y k := by
  classical
  have hk' := Finset.mem_filter.mp hk
  have hpos : 0< -k.im := by
    have hp := ((P.exact_set k).mp hk'.1).2.2
    have him : k.im≤0 := le_of_not_gt (fun h => all_possible_not_upper ell hell h hp)
    have hn : k.im≠0 := by
      intro he
      have hz : k=0 := Complex.ext (by simpa using hk'.2) (by simpa using he)
      have hno := ((P.exact_set k).mp hk'.1).2.1
      apply hno
      simpa [originBox,hz] using And.intro P.ε_pos P.ε_pos
    exact neg_pos.mpr (lt_of_le_of_ne him hn)
  have he : cutPoint (-k.im)=k := by
    apply Complex.ext <;> simp [cutPoint,Complex.mul_re,Complex.mul_im,hk'.2]
  obtain ⟨β,δ,hδ,hAS,hn,hval⟩ := SpectralAxisNamed.actual_named_axis_restoration p ell hell hpos T X Y
  have hb : β=(if k=cutPoint (darbouxGamma (multipoleL ell)) then
      actualASWeightedCoefficient p ell T X Y else 0) := by
    by_cases hfreq : -k.im=darbouxGamma (multipoleL ell)
    · have hkAS : k=cutPoint (darbouxGamma (multipoleL ell)) := by rw [←hfreq];exact he.symm
      rw [if_pos hkAS,hAS hfreq]
      simp only [actualASWeightedCoefficient,hfreq]
    · have hkAS : k≠cutPoint (darbouxGamma (multipoleL ell)) := by
        intro heq
        have hi := congrArg Complex.im heq
        simp only [cutPoint,Complex.mul_im,Complex.neg_re,Complex.I_re,Complex.I_im,
          Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,mul_one,sub_zero,neg_zero,zero_mul] at hi
        exact hfreq (by linarith)
      rw [if_neg hkAS,hn hfreq]
  refine ⟨δ,hδ,?_⟩
  intro η Q hQ
  let G := Classical.choice (actual_axis_pole_block Q hk'.1 hk'.2)
  have hval' := hval P Q (by rw [he];exact hk'.1)
  rw [he] at hval'
  have h := (hval' G hQ).2
  rw [hb] at h
  simpa only [actualAxisGapCut,dif_pos hk] using h

end RWZ.SpectralContourCompletion
