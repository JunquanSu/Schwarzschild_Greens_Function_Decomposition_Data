import RWZ.SpectralContourRefinementLeftContactWindow

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation ExteriorJost
open scoped Topology

noncomputable def fullDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper left : Bool) (T X Y r θ : ℝ) : ℂ :=
  ActualFiniteSpectralContour.integrand p ell hell (bank left) T X Y (kPoint upper r θ)*kTangent upper r θ
noncomputable def directDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y r θ : ℝ) : ℂ :=
  HorizonOriginDirect.weightedDirectK p ell hell T X Y (kPoint upper r θ)*kTangent upper r θ
noncomputable def reflectedDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper left : Bool) (T X Y r θ : ℝ) : ℂ :=
  weightedReflectedK p ell hell (bank left) T X Y (kPoint upper r θ)*kTangent upper r θ

theorem direct_density_regular (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y : ℝ) {r : ℝ} (hr : r≠0) (θ : ℝ) :
    directDensity p ell hell upper T X Y r θ=
      regularDensity (HorizonOriginDirect.numeratorK p ell hell T X Y) 0 (HorizonOriginDirect.side upper) r θ := by
  have he := HorizonOriginDirect.actual_numerator_identity p ell hell T X Y (kPoint_ne_zero upper hr θ)
  change HorizonOriginDirect.weightedDirectK p ell hell T X Y (kPoint upper r θ)*
      tangent (HorizonOriginDirect.side upper) r θ=
    -((HorizonOriginDirect.side upper:ℂ)*I)*HorizonOriginDirect.numeratorK p ell hell T X Y (kPoint upper r θ)
  rw [he]
  unfold kPoint ASFrequencyIndentation.point tangent
  ring

theorem actual_direct_density_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀ upper : Bool,∀ r : ℝ,0<r → r≤ε →
      Continuous (directDensity p ell hell upper T X Y r) := by
  obtain ⟨R,hR,hA⟩ := (HorizonOriginDirect.actual_numerator_analytic p ell hell T X Y).exists_ball_analyticOnNhd
  refine ⟨R/2,half_pos hR,?_⟩
  intro upper r hr hrR
  have hc : Continuous (fun θ=>HorizonOriginDirect.numeratorK p ell hell T X Y (kPoint upper r θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hp : kPoint upper r θ∈Metric.ball (0:ℂ) R := by
      rw [Metric.mem_ball,dist_zero_right,kPoint_norm,abs_of_pos hr]
      exact hrR.trans_lt (half_lt_self hR)
    exact (hA _ hp).continuousAt.comp (by unfold kPoint ASFrequencyIndentation.point radial;fun_prop)
  have heq : directDensity p ell hell upper T X Y r=
      fun θ=>-((HorizonOriginDirect.side upper:ℂ)*I)*HorizonOriginDirect.numeratorK p ell hell T X Y (kPoint upper r θ) := by
    funext θ
    exact direct_density_regular p ell hell upper T X Y hr.ne' θ
  rw [heq]
  exact continuous_const.mul hc

theorem actual_full_density_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∀ (upper left : Bool) (r : ℝ),0<r → r≤ε →
      ContinuousOn (fullDensity p ell hell upper left T X Y r) (Icc (lo left) (hi left)) := by
  obtain ⟨r₁,h₁,h₁q,g₁⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inl rfl) X Y
  obtain ⟨r₂,h₂,h₂q,g₂⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inr rfl) X Y
  refine ⟨min r₁ r₂,lt_min h₁ h₂,?_⟩
  intro upper left r hr hrm
  let σ := bank left
  let δ := if left then r₂ else r₁
  have hσ := bank_sign left
  have hδ : δ<(1/4:ℝ) := by cases left <;> assumption
  have hrδ : r≤δ := by cases left <;> dsimp [δ] <;> exact hrm.trans (by simp)
  have hw : ∀ s : ℂ,s≠0 → ‖s‖≤δ → 0≤(damping s σ).re → ContinuedUP.fullW p ell hell σ s≠0 := by
    cases left with
    | false => exact fun s hs hn hd=>(g₁ s hs hn hd).1
    | true => exact fun s hs hn hd=>(g₂ s hs hn hd).1
  let D := {s : ℂ | s∈closedRayDamping σ ∧ ‖s‖≤δ}
  have hg : ContinuousOn (fun s=>ContinuedUP.green p ell hell σ s X Y) D := by
    intro s hs
    exact (low_frequency_amplitude_bank_green_continuousWithinAt p ell hell hσ X Y hs.1
      (hs.2.trans_lt hδ) (hw s hs.1.2 hs.2 hs.1.1)).mono (fun _ hz=>hz.1)
  let S := fun θ : ℝ=>-I*kPoint upper r θ
  have hS : Continuous S := by unfold S kPoint ASFrequencyIndentation.point radial;fun_prop
  have hm : MapsTo S (Icc (lo left) (hi left)) D := by
    intro θ hθ
    have hk := kPoint_ne_zero upper hr.ne' θ
    have hn : ‖S θ‖=r := by simp [S,kPoint_norm,abs_of_pos hr]
    have hd : (damping (S θ) σ).re=σ*(kPoint upper r θ).re := by
      dsimp [S];simp [damping,speed,Complex.mul_re,Complex.mul_im];ring
    exact ⟨⟨by rw [hd];exact kPoint_closed_bank upper left hr hθ,
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk⟩,by rw [hn];exact hrδ⟩
  have hex : Continuous (fun θ : ℝ=>Complex.exp (-I*kPoint upper r θ*(T:ℂ))) := by
    unfold kPoint ASFrequencyIndentation.point radial;fun_prop
  have ht : Continuous (kTangent upper r) := by unfold kTangent tangent radial;fun_prop
  apply ((hex.continuousOn.mul (hg.comp hS.continuousOn hm)).mul ht.continuousOn).congr
  intro θ hθ
  dsimp [fullDensity,ActualFiniteSpectralContour.integrand,S]
  rw [actual_closed_bank_kernel p ell hell hσ (kPoint_ne_zero upper hr.ne' θ) (kPoint_closed_bank upper left hr hθ)]

theorem actual_density_control (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε K : ℝ,0<ε ∧ 0<K ∧ ∀ (upper left : Bool) (r : ℝ),0<r → r≤ε →
      ContinuousOn (fullDensity p ell hell upper left T X Y r) (Icc (lo left) (hi left)) ∧
      Continuous (directDensity p ell hell upper T X Y r) ∧
      ContinuousOn (reflectedDensity p ell hell upper left T X Y r) (Icc (lo left) (hi left)) ∧
      (∀ θ∈Icc (lo left) (hi left), fullDensity p ell hell upper left T X Y r θ=
        directDensity p ell hell upper T X Y r θ+reflectedDensity p ell hell upper left T X Y r θ) ∧
      (∀ θ∈Icc (lo left) (hi left), ‖fullDensity p ell hell upper left T X Y r θ‖≤K*r) := by
  obtain ⟨ε₁,h₁,g₁⟩ := actual_full_density_continuous p ell hell T X Y
  obtain ⟨ε₂,h₂,g₂⟩ := actual_direct_density_continuous p ell hell T X Y
  obtain ⟨ε₃,h₃,_,g₃⟩ := actual_small_left_split p ell hell T X Y
  obtain ⟨ε₄,K,h₄,_,hK,g₄⟩ := actual_full_integrand_origin_window p ell hell T X Y
  let ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  refine ⟨ε,K,lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),hK,?_⟩
  intro upper left r hr hre
  have h1 : r≤ε₁ := hre.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : r≤ε₂ := hre.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : r≤ε₃ := hre.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : r≤ε₄ := hre.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hF := g₁ upper left r hr h1
  have hD := g₂ upper r hr h2
  have he (θ : ℝ) (hθ : θ∈Icc (lo left) (hi left)) :
      fullDensity p ell hell upper left T X Y r θ=
        directDensity p ell hell upper T X Y r θ+reflectedDensity p ell hell upper left T X Y r θ := by
    have hs := g₃ (bank left) (bank_sign left) (kPoint upper r θ) (kPoint_ne_zero upper hr.ne' θ)
      (by rw [kPoint_norm,abs_of_pos hr];exact h3) (kPoint_closed_bank upper left hr hθ)
    dsimp [fullDensity,directDensity,reflectedDensity]
    rw [hs]
    ring
  refine ⟨hF,hD,?_,he,?_⟩
  · apply (hF.sub hD.continuousOn).congr
    intro θ hθ
    linear_combination -(he θ hθ)
  · intro θ hθ
    have hb := g₄ (bank left) (bank_sign left) (kPoint upper r θ) (kPoint_ne_zero upper hr.ne' θ)
      (by rw [kPoint_norm,abs_of_pos hr];exact h4) (kPoint_closed_bank upper left hr hθ)
    rw [fullDensity,norm_mul,kTangent_norm upper hr]
    exact mul_le_mul_of_nonneg_right hb hr.le

end RWZ.SpectralContourRefinement.LeftContact
