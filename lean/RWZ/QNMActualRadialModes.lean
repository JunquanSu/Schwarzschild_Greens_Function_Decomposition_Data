import RWZ.QNMActualRadialForcing
import RWZ.QNMActualRadialBank

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def freeModel (ell : ℕ) (a R B : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  (ExteriorCriticalReturn.outgoingPlane ell a R B s+
      ExteriorCriticalReturn.incomingPlane ell a R B s*Complex.exp (2*s*(X:ℂ)),
   -ExteriorCriticalReturn.outgoingPlane ell a R B s+
      ExteriorCriticalReturn.incomingPlane ell a R B s*Complex.exp (2*s*(X:ℂ)))

theorem actual_initial_modes (ell : ℕ) (a R B : ℝ) (s : ℂ) (hs : s≠0) :
    minusMode s (fun x=>(normalizedState ell a R B s x).1)
      (fun x=>(normalizedState ell a R B s x).2) (1/R)=2*ExteriorCriticalReturn.outgoingPlane ell a R B s ∧
    plusMode s (fun x=>(normalizedState ell a R B s x).1)
      (fun x=>(normalizedState ell a R B s x).2) (1/R)=2*ExteriorCriticalReturn.incomingPlane ell a R B s := by
  constructor <;> simp only [minusMode,plusMode,normalizedState,actual_initial,seed,
    ExteriorCriticalReturn.outgoingPlane,ExteriorCriticalReturn.incomingPlane]
  <;> field_simp
  <;> ring

/-- The ACTUAL finite real propagation error, including both rows.
Only the proved actual potential mass and actual weighted bound are used. -/
theorem actual_free_error (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : ExteriorCollar.farHeight<B) :
    ∃ M : ℝ,0<M ∧ ∀ R : ℝ,8*(a+1)≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ∀ X : ℝ,1/R≤X → ‖weightedState ell a R B s X-freeModel ell a R B s X‖≤
        M*potentialMass (physicalPotential .axial ell)/‖s‖ := by
  obtain ⟨M,hM,hb⟩ := actual_weighted_uniform ell hell ha hB
  refine ⟨M,hM,?_⟩
  intro R hR s hs X hX
  let q := fun t => (normalizedState ell a R B s t).1
  let p := fun t => (normalizedState ell a R B s t).2
  let V := physicalPotential .axial ell
  let w := fun t => (V t:ℂ)/s
  let Z := Complex.exp (2*s*(X:ℂ))
  let Ip := ∫ t in (1/R:ℝ)..X,Complex.exp (-s*(t:ℂ))*w t*q t
  let Im := ∫ t in (1/R:ℝ)..X,Complex.exp (s*(t:ℂ))*w t*q t
  let A := ExteriorCriticalReturn.outgoingPlane ell a R B s
  let D := ExteriorCriticalReturn.incomingPlane ell a R B s
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hre : s.re≤0 := by
    have hh := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
    rw [Complex.add_re,Complex.ofReal_re] at hh
    linarith [abs_le.mp hh]
  have hq (t : ℝ) : HasDerivAt q (s*p t) t := (actual_normalized_rows ell hell a R B s hs0 t).1
  have hp (t : ℝ) : HasDerivAt p (s*q t+w t*q t) t := (actual_normalized_rows ell hell a R B s hs0 t).2
  have hcV := (physical_potential_properties .axial ell hell).1
  have hiV := (physical_potential_properties .axial ell hell).2.1
  have hw : Continuous w := (continuous_ofReal.comp hcV).div_const s
  have hint := reciprocal_integrals hw hq hp (1/R) X
  have hinit := actual_initial_modes ell a R B s hs0
  have hweighted (t : ℝ) (ht : t∈Icc (1/R) X) : ‖Complex.exp (s*(t:ℂ))*q t‖≤M :=
    (norm_fst_le (weightedState ell a R B s t)).trans (hb R hR s hs t ht.1)
  have hsource := stable_source_integrals hcV hiV hre hX hM.le q hweighted
  have hIm : ‖Im‖≤M*potentialMass V/‖s‖ := hsource.1
  have hIp : ‖Z*Ip‖≤M*potentialMass V/‖s‖ := hsource.2
  have hinitplus : plusMode s q p (1/R)=2*D := hinit.2
  have hinitminus : minusMode s q p (1/R)=2*A := hinit.1
  have hplus : plusMode s q p X=2*D+Ip := by simpa only [hinitplus] using hint.1
  have hminus : minusMode s q p X=2*A-Im := by simpa only [hinitminus] using hint.2
  have he : Z*Complex.exp (-s*(X:ℂ))=Complex.exp (s*(X:ℂ)) := by
    dsimp [Z]
    rw [←Complex.exp_add]
    congr 1
    ring
  have hplus' : Complex.exp (s*(X:ℂ))*(q X+p X)=Z*(2*D+Ip) := by
    calc
      _ = Z*plusMode s q p X := by unfold plusMode; rw [←mul_assoc,he]
      _ = _ := by rw [hplus]
  have hminus' : Complex.exp (s*(X:ℂ))*(q X-p X)=2*A-Im := hminus
  have hrow1 : Complex.exp (s*(X:ℂ))*q X-(A+D*Z)=(Z*Ip-Im)/2 := by
    linear_combination (1/2:ℂ)*hplus'+(1/2:ℂ)*hminus'
  have hrow2 : Complex.exp (s*(X:ℂ))*p X-(-A+D*Z)=(Z*Ip+Im)/2 := by
    linear_combination (1/2:ℂ)*hplus'-(1/2:ℂ)*hminus'
  have heq : weightedState ell a R B s X-freeModel ell a R B s X=((Z*Ip-Im)/2,(Z*Ip+Im)/2) := by
    apply Prod.ext
    · exact hrow1
    · exact hrow2
  rw [heq,Prod.norm_def,norm_div,norm_div,Complex.norm_ofNat]
  apply max_le
  · exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hIp hIm))
      (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)
  · exact ((div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hIp hIm))
      (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

end RWZ.QNMActualRadial
