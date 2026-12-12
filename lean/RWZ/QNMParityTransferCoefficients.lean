import RWZ.QNMParityTransferState

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

theorem spatialSign_norm (X : ℝ) : ‖spatialSign X‖=1 := by
  by_cases hx : 0<X <;> simp [spatialSign,hx]

theorem reflection_factor_error (ell : ℕ) {s : ℂ} (hs : 1≤‖s‖) (hg : 2*‖gamma ell‖≤‖s‖) :
    ‖reflectionFactor ell s+1‖≤4*‖gamma ell‖/‖s‖ := by
  obtain ⟨hb,_hden⟩ := denominator_bound ell (s:=-s) (by simpa using hs) (by simpa using hg)
  have hd : ‖s‖/2≤‖gamma ell+s‖ := by simpa only [norm_neg,sub_neg_eq_add] using hb
  have hn : gamma ell+s≠0 := norm_pos_iff.mp (by linarith)
  have he : reflectionFactor ell s+1=(2*gamma ell)/(gamma ell+s) := by
    unfold reflectionFactor
    field_simp [hn]
    ring
  rw [he,norm_div,norm_mul,Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_left (by positivity : 0≤2*‖gamma ell‖) (by linarith : 0<‖s‖/2) hd).trans_eq (by ring)

/-- Automatic actual-root coefficient defect q+1=O(1/R), so Darboux
normalization cannot change a previously proved relative sqrt correction. -/
theorem actual_reflection_factor_ready (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖reflectionFactor ell (sPole ell hell n)+1‖≤C/realCenter n := by
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell (4*‖gamma ell‖+2) 1
  refine ⟨max Nr Nc,8*‖gamma ell‖+1,by positivity,?_⟩
  intro n hn
  have hf := hroot n ((le_max_left _ _).trans hn)
  have hc := hcut n ((le_max_right _ _).trans hn)
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
  have hro := PhysicalIncidenceN1.real_cutoff ell width_pos hf.projector_admitted
  have hsn := (horizon_critical_outer_leg_disk width_pos.le hro hs).2.1
  have hn1 : 1≤‖sPole ell hell n‖ := by linarith [norm_nonneg (gamma ell),hc.1]
  have hng : 2*‖gamma ell‖≤‖sPole ell hell n‖ := by linarith [hc.1]
  calc
    _ ≤ 4*‖gamma ell‖/‖sPole ell hell n‖ := reflection_factor_error ell hn1 hng
    _ ≤ 4*‖gamma ell‖/(realCenter n/2) := div_le_div_of_nonneg_left (by positivity) (half_pos (realCenter_pos n)) hsn
    _ = (8*‖gamma ell‖)/realCenter n := by ring
    _ ≤ (8*‖gamma ell‖+1)/realCenter n := div_le_div_of_nonneg_right (by linarith) (realCenter_pos n).le

theorem actual_excitation_bound (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →‖excitation ell hell (sPole ell hell n)‖≤C/realCenter n := by
  obtain ⟨Ne,CE,hCE,hE⟩ := actual_center_excitation_rate ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let F := PhysicalIncidenceN1.muBound (height+2)
  have hF : 0<F := Real.exp_pos _
  refine ⟨max Ne Nc,CE+F,by positivity,?_⟩
  intro n hn
  have hne := (le_max_left _ _).trans hn
  have hr1 := (hcut n ((le_max_right _ _).trans hn)).2.2.1
  have hsqrt : 1≤sqrt (realCenter n) := by simpa using sqrt_le_sqrt hr1
  have hc : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ (mem_closedBall_self radius_pos.le)
  have hl := centerLeading_norm (PhysicalIncidenceN1.mu_norm_bounds hc).2
  calc
    _ = ‖(excitation ell hell (sPole ell hell n)-centerLeading n)+centerLeading n‖ := by congr 1; ring
    _ ≤ ‖excitation ell hell (sPole ell hell n)-centerLeading n‖+‖centerLeading n‖ := norm_add_le _ _
    _ ≤ CE/(realCenter n*sqrt (realCenter n))+F/realCenter n := add_le_add (hE n hne) hl
    _ ≤ CE/realCenter n+F/realCenter n := add_le_add_right (by
      rw [←div_div]
      exact div_le_self (by positivity) hsqrt) _
    _ = _ := by ring

end RWZ.QNMParityTransfer
