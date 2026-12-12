import RWZ.ActualBankDarbouxOffSource
import RWZ.QNMResidueAllPositions

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def gamma (ell : ℕ) : ℂ := darbouxGamma (multipoleL ell)
noncomputable def U (ell : ℕ) (X : ℝ) : ℂ := physicalDarbouxU (multipoleL ell) X

theorem incidence_parity (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hs : s∈rayDampingDomain σ) :
    PhysicalIncidence.Ainc .polar ell hell σ s=PhysicalIncidence.Ainc .axial ell hell σ s := by
  unfold PhysicalIncidence.Ainc
  rw [ActualBankDarboux.fullW_parity ell hell hσ hs]

theorem wronskian_germ (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hs : s∈rayDampingDomain σ) :
    (fun t=>ContinuedUP.fullW .polar ell hell σ t)=ᶠ[𝓝 s]
      (fun t=>ContinuedUP.fullW .axial ell hell σ t) := by
  filter_upwards [(ray_damping_domain_open σ).mem_nhds hs] with t ht
  exact ActualBankDarboux.fullW_parity ell hell hσ ht

theorem incidence_derivative_parity (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    {s : ℂ} (hs : s∈rayDampingDomain σ) :
    deriv (PhysicalIncidence.Ainc .polar ell hell σ) s=deriv (PhysicalIncidence.Ainc .axial ell hell σ) s := by
  have he : PhysicalIncidence.Ainc .polar ell hell σ=ᶠ[𝓝 s] PhysicalIncidence.Ainc .axial ell hell σ := by
    filter_upwards [(ray_damping_domain_open σ).mem_nhds hs] with t ht
    exact incidence_parity ell hell hσ ht
  exact he.deriv_eq

/-- Actual polar zeros on the SAME selected disks, including derivatives
and uniqueness. These are not an isospectrality assumption. -/
structure ZRootFacts (ell : ℕ) (hell : 2≤ell) (n : ℕ) : Prop where
  nonzero_frequency : sPole ell hell n≠0
  plus_bank : sPole ell hell n∈rayDampingDomain 1
  gamma_plus : gamma ell+sPole ell hell n≠0
  gamma_minus : gamma ell-sPole ell hell n≠0
  incidence_zero : PhysicalIncidence.Ainc .polar ell hell 1 (sPole ell hell n)=0
  incidence_simple : deriv (PhysicalIncidence.Ainc .polar ell hell 1) (sPole ell hell n)≠0
  wronskian_zero : ContinuedUP.fullW .polar ell hell 1 (sPole ell hell n)=0
  wronskian_simple : deriv (ContinuedUP.fullW .polar ell hell 1) (sPole ell hell n)≠0
  incidence_unique : ∀w∈closedBall (PhysicalQNM.center n) radius,
    PhysicalIncidence.Ainc .polar ell hell 1 w=0 → w=sPole ell hell n
  wronskian_unique : ∀w∈closedBall (PhysicalQNM.center n) radius,
    ContinuedUP.fullW .polar ell hell 1 w=0 → w=sPole ell hell n

theorem selected_z_root_facts (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) : ZRootFacts ell hell n := by
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have hg := (ActualBankDarboux.guards hb (darbouxGamma (multipoleL ell))).2
  have hi := incidence_parity ell hell (Or.inl rfl) hb
  have hid := incidence_derivative_parity ell hell (Or.inl rfl) hb
  have hw := ActualBankDarboux.fullW_parity ell hell (Or.inl rfl) hb
  have hwd := (wronskian_germ ell hell (Or.inl rfl) hb).deriv_eq
  refine ⟨hf.frequency_nonzero,hb,hg.1,hg.2,hi.trans hf.incidence_zero,?_,hw.trans hf.wronskian_zero,?_,?_,?_⟩
  · rw [hid]
    exact hf.incidence_simple
  · rw [hwd]
    exact hf.wronskian_simple
  · intro w hwz hz
    have hbw := (center_disk_plus_bank n w hwz).2.2.1
    exact hf.incidence_unique w hwz ((incidence_parity ell hell (Or.inl rfl) hbw).symm.trans hz)
  · intro w hwz hz
    have hbw := (center_disk_plus_bank n w hwz).2.2.1
    exact hf.wronskian_unique w hwz ((ActualBankDarboux.fullW_parity ell hell (Or.inl rfl) hbw).symm.trans hz)

theorem actual_z_simple_poles (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n → ZRootFacts ell hell n := by
  obtain ⟨N0,C,_hC,hf⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun n hn=>selected_z_root_facts ell hell n (hf n hn)⟩

end RWZ.QNMParityTransfer
