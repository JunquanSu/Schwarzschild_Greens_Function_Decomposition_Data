import RWZ.DarbouxCompactAllUpperSeed

/-! Direct actual C=0 contact cancellation: no parameter continuity premise,
no divided transform, and no inference that the polar inverse vanishes. -/
namespace RWZ.DarbouxCompactAllUpper
open Set GreenKernel PhysicalCompactInverse

noncomputable def rawContact (L : ℝ) (f g : ℝ → ℂ) (X : ℝ) : ℂ :=
  darbouxWave (physicalDarbouxU L) g X+f X

/-- An actual integrating factor, with its nonvanishing proved from positivity. -/
theorem first_order_zero {L : ℝ} (hL : 6≤L) (h : ℝ → ℂ)
    (hd : ∀ X, HasDerivAt h (physicalDarbouxU L X*h X) X)
    (x₀ : ℝ) (hz : h x₀=0) : h=0 := by
  have hp (X : ℝ) : HasDerivAt (fun x => h x*(specialXi L x:ℂ)) 0 X := by
    convert (hd X).mul (xi_complex_derivative hL X) using 1
    ring
  funext X
  have he := is_const_of_deriv_eq_zero (fun x => (hp x).differentiableAt)
    (fun x => (hp x).deriv) X x₀
  rw [hz,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right
    (Complex.ofReal_ne_zero.mpr (special_xi_positive hL X).ne')

/-- The actual inverse source equation gives h'=S h at positive gamma. -/
theorem gamma_contact_derivative (ell : ℕ) (hell : 2≤ell)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (X : ℝ) :
    let L := multipoleL ell
    let s : ℂ := darbouxGamma L
    let hs : 0<s.re := by simpa using gamma_positive (multipole_L_bound ell hell)
    let g := physicalAction .axial ell hell s hs (darbouxAdjointWave (physicalDarbouxU L) f)
    HasDerivAt (rawContact L f g) (physicalDarbouxU L X*rawContact L f g X) X := by
  let L := multipoleL ell
  let s : ℂ := darbouxGamma L
  have hs : 0<s.re := by simpa [s] using gamma_positive (multipole_L_bound ell hell)
  let g := physicalAction .axial ell hell s hs (darbouxAdjointWave (physicalDarbouxU L) f)
  have hbf := DarbouxCompactSource.adjoint_continuous (multipole_L_bound ell hell) hf
  have hbfc := DarbouxCompactSource.adjoint_compact L hfc
  have hg : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    ((physical_inverse .axial ell hell s hs hbf hbfc).2.1.differentiable (by norm_num) x).hasDerivAt
  have hgg := physical_hasDeriv_first .axial ell hell s hs hbf hbfc
  have ht := (DarbouxCompactSource.forced_first (multipole_L_bound ell hell) s f g hg hgg X).add
    (hf.differentiable (by norm_num) X).hasDerivAt
  convert ht using 1
  dsimp [rawContact,darbouxWave,darbouxAdjointWave,s,L]
  ring

/-- BOTH actual right exterior rows make h zero at a derived point.
The source support and moment are actual, not caller-supplied cancellation. -/
theorem gamma_contact_zero (ell : ℕ) (hell : 2≤ell)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let L := multipoleL ell
    let s : ℂ := darbouxGamma L
    let hs : 0<s.re := by simpa using gamma_positive (multipole_L_bound ell hell)
    rawContact L f (physicalAction .axial ell hell s hs
      (darbouxAdjointWave (physicalDarbouxU L) f))=0 := by
  let L := multipoleL ell
  let s : ℂ := darbouxGamma L
  have hs : 0<s.re := by simpa [s] using gamma_positive (multipole_L_bound ell hell)
  let bf := darbouxAdjointWave (physicalDarbouxU L) f
  let H := physicalIN .axial ell hell s hs
  let U := physicalUP .axial ell hell s hs
  let g := physicalAction .axial ell hell s hs bf
  obtain ⟨a,b,hab,hsupp,hl,hr⟩ := DarbouxCompactSource.action_exterior_rows H U bf
    (DarbouxCompactSource.adjoint_compact L hfc)
  obtain ⟨af,bf',haf,hbf,hsf⟩ := exists_cutoff hfc 0
  let x₀ := max b bf'+1
  have hxb : b<x₀ := by dsimp [x₀]; linarith [le_max_left b bf']
  have hxf : bf'<x₀ := by dsimp [x₀]; linarith [le_max_right b bf']
  have hfz : f x₀=0 := by
    apply Classical.byContradiction
    intro hn
    have ht := (hsf hn).2
    linarith
  have hv : g x₀=DarbouxCompactSource.rightMoment H U bf*U.value x₀ := (hr x₀ hxb).1
  have hp : deriv g x₀=DarbouxCompactSource.rightMoment H U bf*deriv U.value x₀ := (hr x₀ hxb).2
  have hu : darbouxWave (physicalDarbouxU L) U.value x₀=0 :=
    physical_UP_gamma_annihilated ell hell x₀
  have hz : rawContact L f g x₀=0 := by
    change deriv g x₀+physicalDarbouxU L x₀*g x₀+f x₀=0
    rw [hv,hp,hfz]
    dsimp [darbouxWave] at hu
    linear_combination (DarbouxCompactSource.rightMoment H U bf)*hu
  exact first_order_zero (multipole_L_bound ell hell) (rawContact L f g)
    (gamma_contact_derivative ell hell hf hfc) x₀ hz

end RWZ.DarbouxCompactAllUpper
