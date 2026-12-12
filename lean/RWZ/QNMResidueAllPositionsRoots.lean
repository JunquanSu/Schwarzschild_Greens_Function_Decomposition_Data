import RWZ.QNMResidueAllPositionsModel

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

theorem target_displacement {s c : ℂ} {F : ℝ}
    (harg : ‖-2*(Real.pi:ℂ)*Complex.I*(s-c)‖≤1)
    (hm : ‖PhysicalIncidenceN1.mu c‖≤F) (hi : ‖(PhysicalIncidenceN1.mu c)⁻¹‖≤F) (X : ℝ) :
    ‖target s X-target c X‖≤4*Real.pi*F*‖s-c‖ := by
  by_cases hx : 0<X
  · simp only [target,if_pos hx,sub_self,norm_zero]
    have hF : 0≤F := (norm_nonneg _).trans hm
    positivity
  · simpa only [target,if_neg hx,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_self] using
      left_mode_displacement harg hm hi

theorem center_target_bound (n : ℕ) (X : ℝ) :
    ‖centerTarget n X‖≤1+PhysicalIncidenceN1.muBound (height+2) := by
  have hc : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ (mem_closedBall_self radius_pos.le)
  by_cases hx : 0<X
  · simp only [centerTarget,target,if_pos hx,Prod.norm_def,norm_one,norm_neg,max_self]
    have hh := Real.exp_pos (2*Real.pi*(height+2))
    change 1≤1+Real.exp (2*Real.pi*(height+2))
    linarith
  · simp only [centerTarget,target,if_neg hx,Prod.norm_def,max_self]
    exact (left_mode_bound hc).trans (by linarith)

/-- ALL actual selected high roots, with no supplied root/radial error
premise. The whole-disk family is evaluated only after its normalization
has been proved safe and its model displacement has been controlled. -/
theorem actual_root_mode_ready (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      hatB ell hell (realCenter n) (sPole ell hell n)≠0 ∧
      ‖mode ell hell (realCenter n) (sPole ell hell n) X-centerTarget n X‖≤C/sqrt (realCenter n) := by
  obtain ⟨Rm,CM,_hRm,hCM,hmode⟩ := actual_mode_disk_ready ell hell width_pos hX
  obtain ⟨Nr,Cr,hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell Rm 1
  let F := PhysicalIncidenceN1.muBound (height+2)
  have hF : 0<F := Real.exp_pos _
  refine ⟨max Nr Nc,CM+2*F*Cr,by positivity,?_⟩
  intro n hn
  have hf := hroot n ((le_max_left _ _).trans hn)
  have hRm' := (hcut n ((le_max_right _ _).trans hn)).1
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ hf.mem_disk
  have hc : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ (mem_closedBall_self radius_pos.le)
  obtain ⟨hB,he⟩ := (hmode (realCenter n) hRm').2 _ hs
  have harg : ‖-2*(Real.pi:ℂ)*Complex.I*(sPole ell hell n-PhysicalQNM.center n)‖≤1 := by
    rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hd : ‖sPole ell hell n-PhysicalQNM.center n‖≤radius := by
      simpa only [mem_closedBall,dist_eq_norm] using hf.mem_disk
    calc
      _ ≤ 2*Real.pi*radius := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1/32 := by unfold radius; field_simp; ring
      _ ≤ 1 := by norm_num
  have hm := target_displacement harg (PhysicalIncidenceN1.mu_norm_bounds hc).1
    (PhysicalIncidenceN1.mu_norm_bounds hc).2 X
  have hmc : ‖target (sPole ell hell n) X-centerTarget n X‖≤2*F*Cr/sqrt (realCenter n) :=
    (hm.trans (mul_le_mul_of_nonneg_left hf.displacement (by positivity))).trans_eq (by
      change 4*Real.pi*F*(Cr/sqrt (realCenter n)/(2*Real.pi))=2*F*Cr/sqrt (realCenter n)
      have hp : 4*Real.pi/(2*Real.pi)=2 := by
        apply (div_eq_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mpr
        ring
      calc
        _ = (4*Real.pi/(2*Real.pi))*(F*Cr/sqrt (realCenter n)) := by ring
        _ = _ := by rw [hp]; ring)
  refine ⟨hB,?_⟩
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (target (sPole ell hell n) X) _).trans
    (add_le_add he hmc)).trans_eq (by ring)

/-- BOTH genuine physical UP rows at ALL fixed nonzero real positions,
now at the actual pole, including the negative and crossed geometries. -/
theorem actual_root_up_rows (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖Complex.exp (sPole ell hell n*((|X|:ℝ):ℂ)) •
        (ContinuedUP.value .axial ell 1 (sPole ell hell n) X,
          ContinuedUP.first .axial ell 1 (sPole ell hell n) X/sPole ell hell n)-centerTarget n X‖≤
        C/sqrt (realCenter n) := by
  obtain ⟨Nm,CM,hCM,hm⟩ := actual_root_mode_ready ell hell hX
  obtain ⟨Nr,Cr,_hCr,hr⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨max Nm Nr,CM,hCM,?_⟩
  intro n hn
  have hf := hr n ((le_max_right _ _).trans hn)
  obtain ⟨hB,he⟩ := hm n ((le_max_left _ _).trans hn)
  rwa [selected_mode_dictionary ell hell n hf hB X] at he

end RWZ.QNMResidueAllPositions
