import RWZ.NegativeRadialJostSplit

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Complex
open scoped Topology

theorem line_reconstruct (r : ℂ) : line r.im r.re=r := by
  simpa only [line] using Complex.re_add_im r

@[simp] theorem flux_line (L : ℝ) (N : ℕ) (y x : ℝ) : flux L N (line y x)=lineFlux L N y x := by
  simp [flux,line]

theorem envelope_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    HasDerivAt (envelope L N) ((r/(r-1))*flux L N r) r := by
  have hd := ((envelope_analytic_bound hL hN).1 r hr).differentiableAt.hasDerivAt
  have hdl : HasDerivAt (envelope L N) (deriv (envelope L N) r) (line r.im r.re) := by rwa [line_reconstruct]
  have hd' := (hdl.comp (r.re:ℂ) ((hasDerivAt_id (r.re:ℂ)).add_const ((r.im:ℂ)*Complex.I))).comp_ofReal
  have hk := envelope_horizontal_hasDeriv hL hN r.im (x:=r.re) hr
  simp only [line_reconstruct,flux] at hk
  have he : deriv (envelope L N) r=(r/(r-1))*flux L N r := by
    simpa only [line,mul_one] using hd'.unique hk
  exact hd.congr_deriv he

theorem flux_deriv_dictionary {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    flux L N r=((r-1)/r)*deriv (envelope L N) r := by
  rw [(envelope_hasDeriv hL hN hr).deriv]
  have ha := cutoff_ge_one L N
  have h0 := far_radial_nonzero (by linarith) hr
  have h1 : r-1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [sub_re,one_re,zero_re] at hh
    have : r.re< -cutoff L N := hr
    linarith
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem flux_analytic {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (flux L N) (domain (cutoff L N)) := by
  intro r hr
  have ha := cutoff_ge_one L N
  have h0 := far_radial_nonzero (by linarith) hr
  have hd : AnalyticAt ℂ (fun z : ℂ=>((z-1)/z)*deriv (envelope L N) z) r :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_id h0).mul
    (((envelope_analytic_bound hL hN).1 r hr).deriv)
  apply hd.congr
  filter_upwards [(domain_open (cutoff L N)).mem_nhds hr] with z hz
  exact (flux_deriv_dictionary hL hN hz).symm

theorem flux_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    HasDerivAt (flux L N)
      (measureCoefficient L r*envelope L N r-(N:ℂ)*(r/(r-1))*flux L N r) r := by
  have hd := ((flux_analytic hL hN) r hr).differentiableAt.hasDerivAt
  have hdl : HasDerivAt (flux L N) (deriv (flux L N) r) (line r.im r.re) := by rwa [line_reconstruct]
  have hd' := (hdl.comp (r.re:ℂ) ((hasDerivAt_id (r.re:ℂ)).add_const ((r.im:ℂ)*Complex.I))).comp_ofReal
  have hk := line_flux_hasDeriv hL hN r.im (x:=r.re) hr
  have he : (fun x : ℝ=>flux L N ((x:ℂ)+(r.im:ℂ)*Complex.I))=lineFlux L N r.im := by
    funext x
    exact flux_line L N r.im x
  simp only [Function.comp_def,id_eq,mul_one] at hd'
  rw [he] at hd'
  have hh := hd'.unique hk
  simp only [line_reconstruct,mul_one,density] at hh
  exact hd.congr_deriv hh

noncomputable def value (L : ℝ) (N : ℕ) (r : ℂ) : ℂ :=
  Complex.exp (((N:ℂ)/2)*phase r)*envelope L N r

/-- Tortoise derivative row, proved to be the actual derivative below. -/
noncomputable def first (L : ℝ) (N : ℕ) (r : ℂ) : ℂ :=
  Complex.exp (((N:ℂ)/2)*phase r)*(((N:ℂ)/2)*envelope L N r+flux L N r)

theorem value_analytic {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (value L N) (domain (cutoff L N)) := by
  intro r hr
  have ha := cutoff_ge_one L N
  have hr0 : r.re<0 := by have : r.re< -cutoff L N := hr;linarith
  exact (analyticAt_const.mul (phase_analytic hr0)).cexp.mul ((envelope_analytic_bound hL hN).1 r hr)

theorem first_analytic {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (first L N) (domain (cutoff L N)) := by
  intro r hr
  have ha := cutoff_ge_one L N
  have hr0 : r.re<0 := by have : r.re< -cutoff L N := hr;linarith
  exact (analyticAt_const.mul (phase_analytic hr0)).cexp.mul
    ((analyticAt_const.mul ((envelope_analytic_bound hL hN).1 r hr)).add (flux_analytic hL hN r hr))

theorem value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    HasDerivAt (value L N) ((r/(r-1))*first L N r) r := by
  have ha := cutoff_ge_one L N
  have hr0 : r.re<0 := by have : r.re< -cutoff L N := hr;linarith
  have hd := (((phase_hasDeriv hr0).const_mul ((N:ℂ)/2)).cexp).mul (envelope_hasDeriv hL hN hr)
  apply hd.congr_deriv
  unfold first
  ring

theorem first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {r : ℂ} (hr : r∈domain (cutoff L N)) :
    HasDerivAt (first L N) ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) r := by
  have ha := cutoff_ge_one L N
  have hr0 : r.re<0 := by have : r.re< -cutoff L N := hr;linarith
  have h0 := far_radial_nonzero (by linarith) hr
  have h1 : r-1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [sub_re,one_re,zero_re] at hh
    linarith
  have hd := (((phase_hasDeriv hr0).const_mul ((N:ℂ)/2)).cexp).mul
    (((envelope_hasDeriv hL hN hr).const_mul ((N:ℂ)/2)).add (flux_hasDeriv hL hN hr))
  apply hd.congr_deriv
  rw [actual_measure_identity L h0 h1]
  unfold value
  ring

end RWZ.NegativeRadialJost
