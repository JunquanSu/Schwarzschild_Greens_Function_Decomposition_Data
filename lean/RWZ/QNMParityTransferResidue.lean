import RWZ.QNMParityTransferRoots

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def reflectionFactor (ell : ℕ) (s : ℂ) : ℂ := (gamma ell-s)/(gamma ell+s)
noncomputable def zExcitation (ell : ℕ) (hell : 2≤ell) (s : ℂ) : ℂ :=
  PhysicalIncidence.Aref .polar ell hell 1 s/(2*s*deriv (PhysicalIncidence.Ainc .polar ell hell 1) s)
noncomputable def zResidue (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) : ℂ :=
  -zExcitation ell hell (sPole ell hell n)*ContinuedUP.value .polar ell 1 (sPole ell hell n) X*
    ContinuedUP.value .polar ell 1 (sPole ell hell n) Y

theorem selected_z_incoming_value (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X : ℝ) :
    (ContinuedUP.incoming .polar ell hell (sPole ell hell n)).value X=
      (reflectionFactor ell (sPole ell hell n)*PhysicalIncidence.Aref .axial ell hell 1 (sPole ell hell n))*
        ContinuedUP.value .polar ell 1 (sPole ell hell n) X := by
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have hi := ActualBankDarboux.incoming_row ell hell (Or.inl rfl) hb X
  have hu := (ActualBankDarboux.up_rows ell hell (Or.inl rfl) hb X).1
  have hc := PhysicalIncidence.connection_rows .axial ell hell (Or.inl rfl) hf.frequency_nonzero hb.le X
  rw [hf.incidence_zero,zero_mul,zero_add,zero_mul,zero_add] at hc
  rw [hc.1,hc.2] at hi
  have he : (gamma ell+sPole ell hell n)*(ContinuedUP.incoming .polar ell hell (sPole ell hell n)).value X=
      (gamma ell-sPole ell hell n)*PhysicalIncidence.Aref .axial ell hell 1 (sPole ell hell n)*
        ContinuedUP.value .polar ell 1 (sPole ell hell n) X := by
    dsimp [gamma]
    linear_combination hi-PhysicalIncidence.Aref .axial ell hell 1 (sPole ell hell n)*hu
  unfold reflectionFactor
  apply mul_left_cancel₀ (selected_z_root_facts ell hell n hf).gamma_plus
  calc
    _ = _ := he
    _ = _ := by
      field_simp [(selected_z_root_facts ell hell n hf).gamma_plus]

/-- BOTH actual incoming state rows at the polar pole, obtained from the
exact value identity and the actual derivative of UP, never an O estimate. -/
theorem selected_z_incoming_rows (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X : ℝ) :
    ((ContinuedUP.incoming .polar ell hell (sPole ell hell n)).value X,
      deriv (ContinuedUP.incoming .polar ell hell (sPole ell hell n)).value X)=
      (reflectionFactor ell (sPole ell hell n)*PhysicalIncidence.Aref .axial ell hell 1 (sPole ell hell n)) •
        (ContinuedUP.value .polar ell 1 (sPole ell hell n) X,
          ContinuedUP.first .polar ell 1 (sPole ell hell n) X) := by
  have hv := selected_z_incoming_value ell hell n hf
  have he := (ContinuedUP.incoming .polar ell hell (sPole ell hell n)).hasDeriv_value X
  have hh := funext hv
  rw [hh] at he
  have hp := he.unique ((ContinuedUP.value_hasDerivAt .polar ell hell 1 (sPole ell hell n) X).const_mul _)
  rw [←hh] at hp
  exact Prod.ext (hv X) hp

/-- Actual reflected coefficient, not just a definition by transfer. -/
theorem selected_z_Aref (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    PhysicalIncidence.Aref .polar ell hell 1 (sPole ell hell n)=
      reflectionFactor ell (sPole ell hell n)*PhysicalIncidence.Aref .axial ell hell 1 (sPole ell hell n) := by
  have hc := selected_z_incoming_rows ell hell n hf 0
  have hcv := congrArg Prod.fst hc
  have hcp := congrArg Prod.snd hc
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul] at hcv hcp
  rw [PhysicalIncidence.Aref_at .polar ell hell 1 (sPole ell hell n) 0,hcv,hcp]
  have hw := ContinuedUP.global_basis_W .polar ell hell (Or.inl rfl) hf.frequency_nonzero
    (center_disk_plus_bank n _ hf.mem_disk).2.2.1.le 0
  have hid (a b c d t : ℂ) : RWZ.wronskian a b (t*c) (t*d)=t*RWZ.wronskian a b c d := by
    unfold RWZ.wronskian
    ring
  rw [hid,hw]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hf.frequency_nonzero)

theorem selected_z_excitation (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    zExcitation ell hell (sPole ell hell n)=reflectionFactor ell (sPole ell hell n)*
      excitation ell hell (sPole ell hell n) := by
  unfold zExcitation excitation
  rw [selected_z_Aref ell hell n hf,incidence_derivative_parity ell hell (Or.inl rfl)
    (center_disk_plus_bank n _ hf.mem_disk).2.2.1]
  ring

/-- Actual polar full-Green residue on its genuine bank, every real X,Y. -/
theorem selected_z_s_residue (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .polar ell hell 1 s X Y)
      (𝓝[≠] (sPole ell hell n)) (𝓝 (zResidue ell hell n X Y)) := by
  let z := sPole ell hell n
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have hz := selected_z_root_facts ell hell n hf
  have hn := (PhysicalIncidence.H_rows_strict_analytic .polar ell hell (min X Y) 1 hb).1.continuousAt.mul
    (ContinuedUP.value_strict_analytic .polar ell hell (Or.inl rfl) (max X Y) z hb).continuousAt
  have hw := (PhysicalIncidence.fullW_strict_analytic .polar ell hell (Or.inl rfl) z hb).differentiableAt.hasDerivAt
  have ht := simple_quotient_residue hn hw hz.wronskian_zero hz.wronskian_simple
  have hc := (PhysicalIncidence.connection_rows .polar ell hell (Or.inl rfl) hf.frequency_nonzero hb.le (min X Y)).1
  rw [hz.incidence_zero,zero_mul,zero_add] at hc
  have hd : deriv (ContinuedUP.fullW .polar ell hell 1) z=
      (-2*z)*deriv (PhysicalIncidence.Ainc .polar ell hell 1) z := by
    rw [(wronskian_germ ell hell (Or.inl rfl) hb).deriv_eq,hf.source_derivative_normalization,
      incidence_derivative_parity ell hell (Or.inl rfl) hb]
  have he : ((ContinuedUP.incoming .polar ell hell z).value (min X Y)*
      ContinuedUP.value .polar ell 1 z (max X Y))/deriv (ContinuedUP.fullW .polar ell hell 1) z=
      zResidue ell hell n X Y := by
    rw [hc,hd]
    unfold zResidue zExcitation
    rcases le_total X Y with hxy|hyx
    · simp only [min_eq_left hxy,max_eq_right hxy,div_eq_mul_inv,mul_inv_rev,inv_neg]
      ring
    · simp only [min_eq_right hyx,max_eq_left hyx,div_eq_mul_inv,mul_inv_rev,inv_neg]
      ring
  rw [he] at ht
  exact ht

end RWZ.QNMParityTransfer
