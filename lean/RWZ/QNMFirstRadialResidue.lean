import RWZ.QNMFirstRadialResidueSource

/-! Actual RW first profiles and source residues, ALL fixed nonzero
real positions, at the SAME existing physical selected poles. Models
retain actual sPole and its exact multiplier at half-order accuracy.
No centering, time pairing, exceptional lower bound or Z transfer here. -/
namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Minimal agreed consumer API: the SAME frozen normalized source
residue plus Efirst(actual sPole)*v_X*v_Y is O(R^-2), no desired premise. -/
theorem actual_normalized_source_residue_first (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖QNMResidueAllPositions.normalizedResidue ell hell n X Y+
        QNMFirstCorrection.firstExcitationModel ell (realCenter n) (sPole ell hell n)*
          profileValue ell (realCenter n) (sPole ell hell n) X*
          profileValue ell (realCenter n) (sPole ell hell n) Y‖≤C/(realCenter n)^2 := by
  simpa only [firstResidueModel,neg_mul,sub_neg_eq_add] using actual_normalized_residue_model ell hell hX hY

/-- Literal requested formula, including source sign and actual s/mu. -/
theorem actual_normalized_source_residue_explicit (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖QNMResidueAllPositions.normalizedResidue ell hell n X Y+
        ((eta ell (realCenter n):ℂ)/(4*(π:ℂ)*sPole ell hell n*PhysicalIncidenceN1.mu (sPole ell hell n)))*
          profileValue ell (realCenter n) (sPole ell hell n) X*
          profileValue ell (realCenter n) (sPole ell hell n) Y‖≤C/(realCenter n)^2 := by
  obtain ⟨N0,C,hC,hb⟩ := actual_normalized_residue_model ell hell hX hY
  refine ⟨N0,C,hC,fun n hn=>?_⟩
  have he := hb n hn
  rwa [first_residue_model_explicit,neg_mul,neg_mul,sub_neg_eq_add] at he

/-- Automatic physical suffix, residue accuracy and actual source limits
on that SAME suffix. The source identities include every finite X,Y;
only the asymptotic rate excludes X=0 or Y=0. -/
theorem actual_first_residue_ready (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖QNMResidueAllPositions.normalizedResidue ell hell n X Y-firstResidueModel ell (realCenter n) (sPole ell hell n) X Y‖≤C/(realCenter n)^2 ∧
      Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
        (𝓝[≠] (sPole ell hell n)) (𝓝 (residueValue ell hell n X Y)) ∧
      Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-I*k) X Y)
        (𝓝[≠] (kPole ell hell n)) (𝓝 (I*residueValue ell hell n X Y)) := by
  obtain ⟨Nr,C,hC,hr⟩ := actual_normalized_residue_model ell hell hX hY
  obtain ⟨Ns,hs⟩ := actual_source_dictionaries ell hell
  refine ⟨max Nr Ns,C,hC,?_⟩
  intro n hn
  have hd := hs n ((le_max_right _ _).trans hn) X Y
  exact ⟨hr n ((le_max_left _ _).trans hn),hd.1,hd.2.1⟩

end RWZ.QNMFirstRadialResidue
