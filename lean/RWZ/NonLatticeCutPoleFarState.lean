import RWZ.NonLatticeCutPoleFarSplit
import RWZ.NegativeRadialJostState

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Complex NegativeRadialJost
open scoped Topology

@[simp] theorem flux_line (L : ℝ) (β : ℝ) (y x : ℝ) : flux L β (line y x)=lineFlux L β y x := by
  simp [flux,line]

theorem envelope_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    HasDerivAt (envelope L β) ((r/(r-1))*flux L β r) r := by
  have hd := ((envelope_analytic_bound hL hβ).1 r hr).differentiableAt.hasDerivAt
  have hdl : HasDerivAt (envelope L β) (deriv (envelope L β) r) (line r.im r.re) := by rwa [line_reconstruct]
  have hd' := (hdl.comp (r.re:ℂ) ((hasDerivAt_id (r.re:ℂ)).add_const ((r.im:ℂ)*Complex.I))).comp_ofReal
  have hk := envelope_horizontal_hasDeriv hL hβ r.im (x:=r.re) hr
  simp only [line_reconstruct,flux] at hk
  have he : deriv (envelope L β) r=(r/(r-1))*flux L β r := by
    simpa only [line,mul_one] using hd'.unique hk
  exact hd.congr_deriv he

theorem flux_deriv_dictionary {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    flux L β r=((r-1)/r)*deriv (envelope L β) r := by
  rw [(envelope_hasDeriv hL hβ hr).deriv]
  have ha := cutoff_ge_one L β
  have h0 := far_radial_nonzero (by linarith) hr
  have h1 : r-1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [sub_re,one_re,zero_re] at hh
    have : r.re< -cutoff L β := hr
    linarith
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem flux_analytic {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    AnalyticOnNhd ℂ (flux L β) (domain (cutoff L β)) := by
  intro r hr
  have ha := cutoff_ge_one L β
  have h0 := far_radial_nonzero (by linarith) hr
  have hd : AnalyticAt ℂ (fun z : ℂ=>((z-1)/z)*deriv (envelope L β) z) r :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_id h0).mul
    (((envelope_analytic_bound hL hβ).1 r hr).deriv)
  apply hd.congr
  filter_upwards [(domain_open (cutoff L β)).mem_nhds hr] with z hz
  exact (flux_deriv_dictionary hL hβ hz).symm

theorem flux_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    HasDerivAt (flux L β)
      (measureCoefficient L r*envelope L β r-(β:ℂ)*(r/(r-1))*flux L β r) r := by
  have hd := ((flux_analytic hL hβ) r hr).differentiableAt.hasDerivAt
  have hdl : HasDerivAt (flux L β) (deriv (flux L β) r) (line r.im r.re) := by rwa [line_reconstruct]
  have hd' := (hdl.comp (r.re:ℂ) ((hasDerivAt_id (r.re:ℂ)).add_const ((r.im:ℂ)*Complex.I))).comp_ofReal
  have hk := line_flux_hasDeriv hL hβ r.im (x:=r.re) hr
  have he : (fun x : ℝ=>flux L β ((x:ℂ)+(r.im:ℂ)*Complex.I))=lineFlux L β r.im := by
    funext x
    exact flux_line L β r.im x
  simp only [Function.comp_def,id_eq,mul_one] at hd'
  rw [he] at hd'
  have hh := hd'.unique hk
  simp only [line_reconstruct,mul_one,density] at hh
  exact hd.congr_deriv hh

noncomputable def value (L : ℝ) (β : ℝ) (r : ℂ) : ℂ :=
  Complex.exp (((β:ℂ)/2)*phase r)*envelope L β r

/-- Tortoise derivative row, proved to be the actual derivative below. -/
noncomputable def first (L : ℝ) (β : ℝ) (r : ℂ) : ℂ :=
  Complex.exp (((β:ℂ)/2)*phase r)*(((β:ℂ)/2)*envelope L β r+flux L β r)

theorem value_analytic {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    AnalyticOnNhd ℂ (value L β) (domain (cutoff L β)) := by
  intro r hr
  have ha := cutoff_ge_one L β
  have hr0 : r.re<0 := by have : r.re< -cutoff L β := hr;linarith
  exact (analyticAt_const.mul (phase_analytic hr0)).cexp.mul ((envelope_analytic_bound hL hβ).1 r hr)

theorem first_analytic {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    AnalyticOnNhd ℂ (first L β) (domain (cutoff L β)) := by
  intro r hr
  have ha := cutoff_ge_one L β
  have hr0 : r.re<0 := by have : r.re< -cutoff L β := hr;linarith
  exact (analyticAt_const.mul (phase_analytic hr0)).cexp.mul
    ((analyticAt_const.mul ((envelope_analytic_bound hL hβ).1 r hr)).add (flux_analytic hL hβ r hr))

theorem value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    HasDerivAt (value L β) ((r/(r-1))*first L β r) r := by
  have ha := cutoff_ge_one L β
  have hr0 : r.re<0 := by have : r.re< -cutoff L β := hr;linarith
  have hd := (((phase_hasDeriv hr0).const_mul ((β:ℂ)/2)).cexp).mul (envelope_hasDeriv hL hβ hr)
  apply hd.congr_deriv
  unfold first
  ring

theorem first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {r : ℂ} (hr : r∈domain (cutoff L β)) :
    HasDerivAt (first L β) ((r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β r) r := by
  have ha := cutoff_ge_one L β
  have hr0 : r.re<0 := by have : r.re< -cutoff L β := hr;linarith
  have h0 := far_radial_nonzero (by linarith) hr
  have h1 : r-1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [sub_re,one_re,zero_re] at hh
    linarith
  have hd := (((phase_hasDeriv hr0).const_mul ((β:ℂ)/2)).cexp).mul
    (((envelope_hasDeriv hL hβ hr).const_mul ((β:ℂ)/2)).add (flux_hasDeriv hL hβ hr))
  apply hd.congr_deriv
  rw [actual_measure_identity L h0 h1]
  unfold value
  ring

end RWZ.NonLatticeCutPole.Far
