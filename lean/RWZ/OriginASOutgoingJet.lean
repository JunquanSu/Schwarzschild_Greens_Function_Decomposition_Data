import RWZ.OriginASOutgoingEquation

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originASOutgoingInitialState (ell : ℕ) (w0 : ℂ) : RadialState :=
  (originASOutgoingRadial ell (Complex.exp w0),originASOutgoingXRow ell (Complex.exp w0))

theorem origin_as_outgoing_wronskian_eventually_nonzero (ell : ℕ) (hell : 2≤ell) :
    ∀ᶠ ρ in 𝓝[≠] (0:ℂ), wronskian
      (originRegularPhysical (multipoleL ell) (originASGamma (multipoleL ell)) ρ)
      (originRegularXState (multipoleL ell) (originASGamma (multipoleL ell)) ρ)
      (originASOutgoingRadial ell ρ) (originASOutgoingXRow ell ρ)≠0 := by
  exact (origin_as_outgoing_wronskian_limit ell).eventually_ne
    (mul_ne_zero (by norm_num) (origin_as_outgoing_numerator_zero_nonzero ell hell))

/-- Nonvacuous actual small circle with a derived nonzero incidence of
our actual selected exterior-AS meromorphic wave on the irregular column. -/
theorem origin_as_outgoing_circle_nonzero (ell : ℕ) (hell : 2≤ell) :
    ∃ w0 : ℂ, ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell)
      (originASGamma (multipoleL ell)) 0 ∧
      wronskian (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1
        (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
        (originASOutgoingInitialState ell w0).1 (originASOutgoingInitialState ell w0).2≠0 := by
  let r := physicalOriginFrequencyRadius (multipoleL ell) (originASGamma (multipoleL ell)) 0
  have hr : 0<r := physical_origin_frequency_radius_pos _ _ _
  have hs0 : ∀ᶠ ρ : ℂ in 𝓝 0, ‖ρ‖<r := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with ρ hρ
    exact mem_ball_zero_iff.mp hρ
  have hs : ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ‖ρ‖<r := hs0.filter_mono nhdsWithin_le_nhds
  have h00 : ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ρ≠0 := self_mem_nhdsWithin
  obtain ⟨ρ,h0,hρ,hW⟩ := (h00.and
    (hs.and (origin_as_outgoing_wronskian_eventually_nonzero ell hell))).exists
  have hρ0 : ρ≠0 := h0
  refine ⟨Complex.log ρ,?_,?_⟩
  · rwa [Complex.exp_log hρ0]
  · simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitArgument,
      Complex.ofReal_zero,mul_zero,add_zero,physicalOriginRegularLift,physicalOriginRegularLiftXState,
      originASOutgoingInitialState,Complex.exp_log hρ0] using hW

/-- Actual local physical circuit on the FIXED actual AS outgoing state,
not a fitted singular basis state or frequency-dependent initial datum. -/
theorem origin_as_outgoing_actual_circuit_derivative (first : Bool) (ell : ℕ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell)
      (originASGamma (multipoleL ell)) 0) :
    HasDerivAt (fun ν => if first then
      (physicalOriginOrbitPropagator (multipoleL ell) ν w0 (2*π) (originASOutgoingInitialState ell w0)).2
      else (physicalOriginOrbitPropagator (multipoleL ell) ν w0 (2*π) (originASOutgoingInitialState ell w0)).1)
      ((((π:ℂ)*I*originASGamma (multipoleL ell))*
        (wronskian (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1
          (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
          (originASOutgoingInitialState ell w0).1 (originASOutgoingInitialState ell w0).2/4))*
        (if first then (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
          else (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1))
      (originASGamma (multipoleL ell)) :=
  origin_as_actual_circuit_derivative first (multipoleL ell) w0 hw (originASOutgoingInitialState ell w0)

/-- Actual derived outgoing irregular coefficient makes the actual local
AS frequency response nonzero for EVERY physical integer ell>=2. Global
bank-path/qRWprime identification is still a distinct consumer. -/
theorem origin_as_outgoing_actual_nonzero_jet (ell : ℕ) (hell : 2≤ell) :
    ∃ w0 : ℂ,
      ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell) (originASGamma (multipoleL ell)) 0 ∧
      (∀ v : RadialState, physicalOriginOrbitPropagator (multipoleL ell) (originASGamma (multipoleL ell))
        w0 (2*π) v=v) ∧
      deriv (fun ν => (physicalOriginOrbitPropagator (multipoleL ell) ν w0 (2*π)
        (originASOutgoingInitialState ell w0)).1) (originASGamma (multipoleL ell))≠0 := by
  obtain ⟨w0,hw,hW⟩ := origin_as_outgoing_circle_nonzero ell hell
  refine ⟨w0,hw,?_,?_⟩
  · intro v
    exact physical_origin_orbit_exceptional_identity (multipoleL ell) (originASGamma (multipoleL ell)) w0 0
      (by norm_num) (by simp [originASGamma]) hw v
  · have hd := (origin_as_outgoing_actual_circuit_derivative false ell w0 hw).deriv
    simp only [Bool.false_eq_true,if_false] at hd
    rw [hd]
    have hγ : originASGamma (multipoleL ell)≠0 := by
      intro h
      have hp := origin_as_gamma_positive ell hell
      simp [h] at hp
    have hF := (physical_origin_orbit_domain (multipoleL ell) (originASGamma (multipoleL ell))
      (originASGamma (multipoleL ell)) w0 0 (by norm_num) (by norm_num [mem_closedBall]) hw).2.2
    have hF' : (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1≠0 := by
      simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitArgument,Complex.ofReal_zero,
        mul_zero,add_zero,physicalOriginRegularLift] using hF
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero) hγ)
        (div_ne_zero hW (by norm_num))) hF'

end RWZ
