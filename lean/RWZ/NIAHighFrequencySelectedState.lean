import RWZ.NIAHighFrequencyReality

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

noncomputable def normalizedHX (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R X : ℝ) (s : ℂ) : ℂ :=
  normalizingPhase s*(PhysicalIncidenceProjector.hatState p ell hell R X s).2

theorem normalized_h_space_derivatives (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (fun Y => normalizedH p ell hell R Y s) (normalizedHX p ell hell R X s) X ∧
    HasDerivAt (fun Y => normalizedHX p ell hell R Y s)
      ((s^2+(physicalPotential p ell X:ℂ))*normalizedH p ell hell R X s) X := by
  have hh := PhysicalIncidenceProjector.hatState_hasDerivAt p ell hell R s X
  have h1 : HasDerivAt (fun Y => (PhysicalIncidenceProjector.hatState p ell hell R Y s).1)
      (PhysicalIncidenceProjector.hatState p ell hell R X s).2 X := hh.fst
  have h2 : HasDerivAt (fun Y => (PhysicalIncidenceProjector.hatState p ell hell R Y s).2)
      ((s^2+(physicalPotential p ell X:ℂ))*(PhysicalIncidenceProjector.hatState p ell hell R X s).1) X := hh.snd
  constructor
  · exact h1.const_mul (normalizingPhase s)
  · convert h2.const_mul (normalizingPhase s) using 1
    dsimp [normalizedH]
    ring

theorem normalized_hx_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a) (X : ℝ) :
    conj (normalizedHX p ell hell R X (-(ν:ℂ)))=normalizedHX p ell hell R X (-(ν:ℂ)) := by
  have hd := (normalized_h_space_derivatives p ell hell R (-(ν:ℂ)) X).1
  have hc := (Complex.conjCLE:ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt X hd
  have he : (fun Y => conj (normalizedH p ell hell R Y (-(ν:ℂ))))=
      (fun Y => normalizedH p ell hell R Y (-(ν:ℂ))) :=
    funext (fun Y => normalized_h_real p ell hell ha hR hs Y)
  change HasDerivAt (fun Y => conj (normalizedH p ell hell R Y (-(ν:ℂ))))
    (conj (normalizedHX p ell hell R X (-(ν:ℂ)))) X at hc
  rw [he] at hc
  exact hc.unique hd

noncomputable def selectedW (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R σ X : ℝ) (s : ℂ) : ℂ :=
  wronskian (normalizedH p ell hell R X s) (normalizedHX p ell hell R X s)
    (ContinuedUP.value p ell σ s X) (ContinuedUP.first p ell σ s X)

theorem selected_w_const (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R σ : ℝ) (s : ℂ) (X Y : ℝ) : selectedW p ell hell R σ X s=selectedW p ell hell R σ Y s := by
  have hw (Z : ℝ) : HasDerivAt (fun Z => selectedW p ell hell R σ Z s) 0 Z := by
    have hh := normalized_h_space_derivatives p ell hell R s Z
    convert (hh.1.mul (ContinuedUP.first_hasDerivAt p ell hell σ s Z)).sub
      ((ContinuedUP.value_hasDerivAt p ell hell σ s Z).mul hh.2) using 1
    dsimp [selectedW,wronskian]
    ring
  exact is_const_of_deriv_eq_zero (fun Z => (hw Z).differentiableAt) (fun Z => (hw Z).deriv) X Y

theorem selected_w_incidence (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) a)
    (hd : 0≤(damping s σ).re) (X : ℝ) :
    selectedW p ell hell R σ X s=(-2*s)*normalizingPhase s*
      PhysicalIncidenceProjector.hatA p ell hell a R σ s := by
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  rw [selected_w_const p ell hell R σ s X (1/R)]
  have he := PhysicalIncidenceProjector.hatA_wronskian p ell hell a R σ hs0
  rw [PhysicalIncidenceProjector.collar_actual_overlap p ell hell ha hR hσ hs hd] at he
  rw [he]
  unfold selectedW normalizedH normalizedHX wronskian
  dsimp only [Prod.fst,Prod.snd]
  field_simp [hs0]
  ring

theorem selected_w_real_conjugate (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hν : 0<ν) (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a) (X : ℝ) :
    selectedW p ell hell R (-1) X (-(ν:ℂ))=conj (selectedW p ell hell R 1 X (-(ν:ℂ))) := by
  have hu := nia_density_real_up_banks p ell hell hν X
  unfold selectedW
  rw [hu.1,hu.2]
  simp only [wronskian,map_sub,map_mul,
    normalized_h_real p ell hell ha hR hs X,normalized_hx_real p ell hell ha hR hs X]

end RWZ.NIAHighFrequency
