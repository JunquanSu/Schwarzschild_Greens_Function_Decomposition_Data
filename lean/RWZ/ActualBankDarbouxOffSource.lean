import RWZ.ActualBankDarbouxGreen

namespace RWZ.ActualBankDarboux
open Set Filter Complex ExteriorJost GreenKernel
open scoped Topology
set_option maxHeartbeats 1800000

/-- Source-end action after integration by parts of B=-partial+U. -/
noncomputable def sourceAction (V : ℝ → ℂ) (g : ℝ → ℝ → ℂ) (X Y : ℝ) : ℂ :=
  deriv (fun y => g X y) Y+V Y*g X Y
/-- Ordinary D_X D_Y. The diagonal has separate source/contact bookkeeping. -/
noncomputable def doubleAction (V : ℝ → ℂ) (g : ℝ → ℝ → ℂ) (X Y : ℝ) : ℂ :=
  deriv (fun x => sourceAction V g x Y) X+V X*sourceAction V g X Y

private theorem source_left (V H U : ℝ → ℂ) (W : ℂ) {X Y : ℝ} (hXY : X<Y)
    (hU : HasDerivAt U (deriv U Y) Y) :
    sourceAction V (kernel H U W) X Y = H X*(deriv U Y+V Y*U Y)/W := by
  have h := kernel_hasDerivAt_of_gt (H:=H) W hXY hU
  have he : (fun y => kernel H U W X y) = (fun y => kernel H U W y X) :=
    funext (fun y => kernel_reciprocity H U W X y)
  unfold sourceAction
  rw [he,h.deriv,kernel_of_le H U W hXY.le]
  ring

private theorem source_right (V H U : ℝ → ℂ) (W : ℂ) {X Y : ℝ} (hXY : Y<X)
    (hH : HasDerivAt H (deriv H Y) Y) :
    sourceAction V (kernel H U W) X Y = (deriv H Y+V Y*H Y)*U X/W := by
  have h := kernel_hasDerivAt_of_lt (U:=U) W hXY hH
  have he : (fun y => kernel H U W X y) = (fun y => kernel H U W y X) :=
    funext (fun y => kernel_reciprocity H U W X y)
  unfold sourceAction
  rw [he,h.deriv,kernel_of_ge H U W hXY.le]
  ring

/-- The ordinary off-source double action follows from the explicit
kernel and genuine real derivatives; no PDE or parity conclusion is input. -/
theorem kernel_doubleAction (V H U : ℝ → ℂ) (W : ℂ)
    (hH : ∀ X, HasDerivAt H (deriv H X) X)
    (hU : ∀ X, HasDerivAt U (deriv U X) X) {X Y : ℝ} (hXY : X≠Y) :
    doubleAction V (kernel H U W) X Y =
      (deriv H (min X Y)+V (min X Y)*H (min X Y))*
        (deriv U (max X Y)+V (max X Y)*U (max X Y))/W := by
  rcases lt_or_gt_of_ne hXY with hlt|hgt
  · have hd : HasDerivAt (fun x => sourceAction V (kernel H U W) x Y)
        (deriv H X*(deriv U Y+V Y*U Y)/W) X := by
      apply (((hH X).mul_const (deriv U Y+V Y*U Y)).div_const W).congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
      exact source_left V H U W hx (hU Y)
    unfold doubleAction
    rw [hd.deriv,source_left V H U W hlt (hU Y),min_eq_left hlt.le,max_eq_right hlt.le]
    ring
  · have hd : HasDerivAt (fun x => sourceAction V (kernel H U W) x Y)
        ((deriv H Y+V Y*H Y)*deriv U X/W) X := by
      apply (((hU X).const_mul (deriv H Y+V Y*H Y)).div_const W).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
      exact source_right V H U W hx (hH Y)
    unfold doubleAction
    rw [hd.deriv,source_right V H U W hgt (hH Y),min_eq_right hgt.le,max_eq_left hgt.le]
    ring

/-- Actual off-source full Green identity. Source-end sign is PLUS.
All families are actual constructors; only physical/domain/sourceW guards.
No connection or desired parity assumption is present. -/
theorem green_off_source (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ)
    (hW : ContinuedUP.fullW .axial ell hell σ s ≠ 0) {X Y : ℝ} (hXY : X≠Y) :
    ContinuedUP.green .polar ell hell σ s X Y =
      doubleAction (physicalDarbouxU (multipoleL ell))
        (ContinuedUP.green .axial ell hell σ s) X Y/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) := by
  have he := kernel_doubleAction (physicalDarbouxU (multipoleL ell))
    (ContinuedUP.incoming .axial ell hell s).value (ContinuedUP.value .axial ell σ s)
    (ContinuedUP.fullW .axial ell hell σ s)
    (ContinuedUP.incoming .axial ell hell s).hasDeriv_value
    (fun x => (ContinuedUP.value_hasDerivAt .axial ell hell σ s x).differentiableAt.hasDerivAt) hXY
  change doubleAction _ (ContinuedUP.green .axial ell hell σ s) X Y = _ at he
  rw [green_minmax ell hell hσ hd hW X Y,he,ContinuedUP.value_derivative .axial ell hell σ s]
  rw [div_div]
  congr 1
  ring

/-- Exact BOTH-bank physical k version, with X != Y. -/
theorem lower_bank_off_source (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {k : ℂ} (_hlower : k.im<0)
    (hside : 0<σ*k.re) (hW : ContinuedUP.fullW .axial ell hell σ (-I*k)≠0)
    {X Y : ℝ} (hXY : X≠Y) :
    ContinuedUP.green .polar ell hell σ (-I*k) X Y =
      doubleAction (physicalDarbouxU (multipoleL ell))
        (ContinuedUP.green .axial ell hell σ (-I*k)) X Y/
        ((darbouxGamma (multipoleL ell):ℂ)^2-(-I*k)^2) :=
  green_off_source ell hell hσ (lower_bank_domain hside) hW hXY

end RWZ.ActualBankDarboux
