import SPR.N9.TwoPrices.TrueEnd
import SPR.N9.Laurent.Mean

/-!
# Remove the two intervening true roots before applying Rolle's theorem
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Fourth Filter Set
open Terminal.Frame
variable (C : Layout)

def Fbar (t : ℝ) := C.lead true false * ((C.α-t)*(C.Y-t)*(C.O-t)) * (-1)
def Hbar (t : ℝ) := C.lead false false * (t*(t-C.ξ)*(C.N-t))
def big (t : ℝ) := (C.sheet false true).eval t
def E := (source C).width

theorem Ew (t : ℝ) : (E C).eval t = C.W true t := by
  unfold E Interval.Source.width
  rw [taylor_eval]
  rfl

theorem F_at (t : ℝ) : (C.F false).eval t = (t-C.i)*Fbar C t := by
  rw [C.Fminus,Fbar]
  ring
theorem H_at (t : ℝ) : (C.H false).eval t = -(t-C.K)*Hbar C t := by
  rw [C.Hplus,Hbar]
  ring

def lhs (t : ℝ) := C.Vw.eval t * (E C).eval t * Hbar C t
def rhs (t : ℝ) := big C t * Fbar C t

theorem remove {t : ℝ} (hz : (C.sheet false false).eval t = 0) :
    (t-C.K)*lhs C t = (t-C.i)*rhs C t := by
  have he : big C t = C.Xw.eval t*(E C).eval t := by
    rw [big,actual,Ew,Layout.W,Shift.Data.W,eval_sub]
    rw [actual] at hz
    simp only [F,taylor_eval] at hz ⊢
    linarith only [hz]
  rw [actual,H_at,F_at] at hz
  rw [lhs,rhs,he]
  linear_combination -(E C).eval t * hz

def affine (t : ℝ) := (C.K-C.u)*(C.v-C.i)-(t-C.u)*(C.K-C.i)
def common := (C.i-C.u)*(C.v-C.i)

theorem at_u : affine C C.u * lhs C C.u = common C * rhs C C.u := by
  have he : (C.sheet false false).eval C.u = 0 := by
    rw [sheet,taylor_eval,u,sub_add_cancel]
    exact C.four.zero _ _ (by decide) (by decide)
  rw [affine,common,sub_self,zero_mul,sub_zero]
  linear_combination -(C.v-C.i) * remove C he

theorem at_v : affine C C.v * lhs C C.v = common C * rhs C C.v := by
  have he : (C.sheet false false).eval C.v = 0 := by
    rw [sheet,taylor_eval,v,sub_add_cancel]
    exact C.fourH.zero _ _ (by decide) (by decide)
  rw [affine,common]
  linear_combination (C.i-C.u) * remove C he

end
end SPR.N9.SecantPins
