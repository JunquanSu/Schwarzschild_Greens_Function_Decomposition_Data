import RWZ.QNMParityTransferSharpMode

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def stateMap (ell : ℕ) (X : ℝ) (s : ℂ) (v : RadialState) : RadialState :=
  ((s*v.2+U ell X*v.1)/(gamma ell-s),
   ((s+(U ell X^2-gamma ell^2)/s)*v.1+U ell X*v.2)/(gamma ell-s))
noncomputable def mapConstant (ell : ℕ) (X : ℝ) : ℝ :=
  2*(‖gamma ell‖+‖U ell X‖+‖U ell X^2-gamma ell^2‖+1)

theorem state_map_smul (ell : ℕ) (X : ℝ) (s a : ℂ) (v : RadialState) :
    stateMap ell X s (a • v)=a • stateMap ell X s v := by
  simp only [stateMap,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> simp only [div_eq_mul_inv] <;> ring

/-- Actual BOTH normalized derivative rows, automatic exceptional guards. -/
theorem actual_up_state_map (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hd : s∈rayDampingDomain σ) (X : ℝ) :
    (ContinuedUP.value .polar ell σ s X,ContinuedUP.first .polar ell σ s X/s)=
      stateMap ell X s (ContinuedUP.value .axial ell σ s X,ContinuedUP.first .axial ell σ s X/s) := by
  obtain ⟨hs0,_hg,hden⟩ := ActualBankDarboux.guards hd (darbouxGamma (multipoleL ell))
  obtain ⟨hv,hp⟩ := ActualBankDarboux.up_rows ell hell hσ hd X
  unfold stateMap gamma U
  apply Prod.ext
  · dsimp only
    apply (eq_div_iff hden).mpr
    have hc : s*(ContinuedUP.first .axial ell σ s X/s)=ContinuedUP.first .axial ell σ s X := by field_simp
    rw [hc,mul_comm]
    exact hv
  · dsimp only
    field_simp [hs0,hden]
    linear_combination s*hp

theorem denominator_bound (ell : ℕ) {s : ℂ} (hs : 1≤‖s‖) (hg : 2*‖gamma ell‖≤‖s‖) :
    ‖s‖/2≤‖gamma ell-s‖ ∧ gamma ell-s≠0 := by
  have hh := norm_sub_norm_le s (gamma ell)
  rw [norm_sub_rev s (gamma ell)] at hh
  have hd : ‖s‖/2≤‖gamma ell-s‖ := by linarith
  exact ⟨hd,norm_pos_iff.mp (by linarith)⟩

/-- Exact normalized Darboux map is -swap plus O(1/|s|). -/
theorem state_map_free_error (ell : ℕ) (X : ℝ) {s : ℂ} (hs : 1≤‖s‖)
    (hg : 2*‖gamma ell‖≤‖s‖) (v : RadialState) :
    ‖stateMap ell X s v-(-v.2,-v.1)‖≤mapConstant ell X*‖v‖/‖s‖ := by
  have hsn : 0<‖s‖ := by linarith
  have hs0 : s≠0 := norm_pos_iff.mp hsn
  obtain ⟨hdb,hden⟩ := denominator_bound ell hs hg
  let T := ‖gamma ell‖+‖U ell X‖+‖U ell X^2-gamma ell^2‖+1
  have hT : 0≤T := by dsimp [T]; positivity
  have hsmall : ‖(U ell X^2-gamma ell^2)/s‖≤‖U ell X^2-gamma ell^2‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hs
  have row (num : ℂ) (hn : ‖num‖≤T*‖v‖) : ‖num/(gamma ell-s)‖≤mapConstant ell X*‖v‖/‖s‖ := by
    rw [norm_div]
    calc
      _ ≤ (T*‖v‖)/‖gamma ell-s‖ := div_le_div_of_nonneg_right hn (norm_nonneg _)
      _ ≤ (T*‖v‖)/(‖s‖/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hdb
      _ = _ := by dsimp [T,mapConstant]; ring
  have hn1 : ‖U ell X*v.1+gamma ell*v.2‖≤T*‖v‖ := by
    calc
      _ ≤ ‖U ell X‖*‖v.1‖+‖gamma ell‖*‖v.2‖ := by simpa only [norm_mul] using norm_add_le (U ell X*v.1) (gamma ell*v.2)
      _ ≤ ‖U ell X‖*‖v‖+‖gamma ell‖*‖v‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
      _ ≤ _ := by dsimp [T]; nlinarith [norm_nonneg (U ell X^2-gamma ell^2),norm_nonneg v]
  have hn2 : ‖(gamma ell+(U ell X^2-gamma ell^2)/s)*v.1+U ell X*v.2‖≤T*‖v‖ := by
    calc
      _ ≤ (‖gamma ell‖+‖(U ell X^2-gamma ell^2)/s‖)*‖v‖+‖U ell X‖*‖v‖ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul (norm_add_le _ _) (norm_fst_le v) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
      _ ≤ (‖gamma ell‖+‖U ell X^2-gamma ell^2‖)*‖v‖+‖U ell X‖*‖v‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hsmall _) (norm_nonneg _)) _
      _ ≤ _ := by dsimp [T]; nlinarith [norm_nonneg v]
  have hi : stateMap ell X s v-(-v.2,-v.1)=
      ((U ell X*v.1+gamma ell*v.2)/(gamma ell-s),
       ((gamma ell+(U ell X^2-gamma ell^2)/s)*v.1+U ell X*v.2)/(gamma ell-s)) := by
    unfold stateMap
    apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub]
    <;> field_simp [hs0,hden]
    <;> ring
  rw [hi,Prod.norm_def]
  exact max_le (row _ hn1) (row _ hn2)

theorem slope_reflection_norm (X : ℝ) (v : RadialState) :
    ‖(-v.2,-v.1)-spatialSign X • v‖=‖slopeDefect X v‖ := by
  by_cases hx : 0<X
  · simp only [spatialSign,slopeDefect,if_pos hx,one_smul]
    have he : (-v.2,-v.1)-v=(-(v.1+v.2),-(v.1+v.2)) := by
      apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub] <;> ring
    rw [he,Prod.norm_def,norm_neg,max_self]
  · simp only [spatialSign,slopeDefect,if_neg hx]
    have he : (-v.2,-v.1)-(-1:ℂ) • v=(v.1-v.2,-(v.1-v.2)) := by
      apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    rw [he,Prod.norm_def,norm_neg,max_self]

end RWZ.QNMParityTransfer
