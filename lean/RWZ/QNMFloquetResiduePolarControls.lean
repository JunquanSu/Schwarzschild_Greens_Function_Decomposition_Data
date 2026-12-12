import RWZ.QNMFloquetResiduePolar

namespace RWZ.QNMFloquetResiduePolar.Controls
open Complex Set Filter PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem actual_ell2_both_banks :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      QNMFloquetResiduePhysical.RootDictionary .polar 2 (by decide) 1 1 (sPole 2 (by decide) n) ∧
      QNMFloquetResiduePhysical.RootDictionary .polar 2 (by decide) (-1) 1 (conj (sPole 2 (by decide) n)) :=
  actual_selected_both_banks 2 (by decide) 1 (by norm_num)

theorem actual_ell3_fixed_h2 :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      QNMFloquetResiduePhysical.RootDictionary .polar 3 (by decide) 1 2 (sPole 3 (by decide) n) ∧
      QNMFloquetResiduePhysical.RootDictionary .polar 3 (by decide) (-1) 2 (conj (sPole 3 (by decide) n)) :=
  actual_selected_both_banks 3 (by decide) 2 (by norm_num)

/-- Actual polar frequency derivatives, with no supplied physical pole or
monodromy nonvanishing premise. -/
theorem actual_ell2_both_derivatives :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      deriv (QNMFloquetResiduePhysical.kappa .polar 2 1 1) (sPole 2 (by decide) n)≠0 ∧
      deriv (QNMFloquetResiduePhysical.kappa .polar 2 (-1) 1) (conj (sPole 2 (by decide) n))≠0 := by
  obtain ⟨N0,hd⟩ := actual_ell2_both_banks
  exact ⟨N0,fun n hn => ⟨(hd n hn).1.actual_kappa_simple,(hd n hn).2.actual_kappa_simple⟩⟩

/-- Exact limits include a zero-position diagonal; rate exclusions do not
restrict this source-normalization identity. -/
theorem actual_ell2_zero_diagonal :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      Tendsto (fun s : ℂ => (s-sPole 2 (by decide) n)*ContinuedUP.green .polar 2 (by decide) 1 s 0 0)
        (𝓝[≠] (sPole 2 (by decide) n))
        (𝓝 (QNMFloquetResiduePhysical.residue .polar 2 1 1 (sPole 2 (by decide) n) 0 0)) ∧
      Tendsto (fun s : ℂ => (s-conj (sPole 2 (by decide) n))*ContinuedUP.green .polar 2 (by decide) (-1) s 0 0)
        (𝓝[≠] (conj (sPole 2 (by decide) n)))
        (𝓝 (QNMFloquetResiduePhysical.residue .polar 2 (-1) 1 (conj (sPole 2 (by decide) n)) 0 0)) := by
  obtain ⟨N0,hd⟩ := actual_ell2_both_banks
  exact ⟨N0,fun n hn => ⟨(hd n hn).1.s_residue 0 0,(hd n hn).2.s_residue 0 0⟩⟩

theorem actual_ell2_old_source_dictionary :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →∀X Y : ℝ,
      QNMFloquetResiduePhysical.residue .polar 2 1 1 (sPole 2 (by decide) n) X Y=
        QNMParityTransfer.zResidue 2 (by decide) n X Y := by
  obtain ⟨N0,hd⟩ := actual_selected_source_dictionary 2 (by decide) 1 (by norm_num)
  exact ⟨N0,fun n hn => (hd n hn).2.2⟩

/-- Finite controls: gamma=4,s=1, aZ=10/3,Ainc'=1,gap=8/3. -/
theorem known_polar_scalar : ((3/10:ℂ)/(-2*1*1))= -(8/3)/(2*1*((8/3)*(10/3)*1)) := by norm_num

theorem wrong_polar_source_sign_rejected : ((3/10:ℂ)/(-2*1*1))≠ (8/3)/(2*1*((8/3)*(10/3)*1)) := by norm_num

theorem normalized_darboux_W_control : ((4:ℂ)^2-1^2)/((4+1)*(4-1))=1 := by norm_num

end RWZ.QNMFloquetResiduePolar.Controls
