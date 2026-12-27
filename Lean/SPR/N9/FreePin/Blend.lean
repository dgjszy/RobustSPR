import SPR.N9.FreePin.Layout
import SPR.N9.Terminal.Contradiction

/-!
# Sliding two interior tests without changing either late jet
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def toll (t : ℝ) := (C.H false).eval t * (C.F true).eval t *
    (C.sheet true false).eval t

def bid (W : ℝ[X]) (t : ℝ) := C.toll t + W.eval t * (C.sheet false true).eval t

def old := C.H true * C.F false

theorem old_read (t : ℝ) : C.bid C.old t = C.base.eval t := by
  rw [bid,toll,old,base,taylor_eval,diagonal C.D false true]
  simp only [H,F,sheet,eval_add,eval_mul,taylor_eval,Bool.not_true,Bool.not_false]
  ring

def delta (W : ℝ[X]) (e : ℝ) := Polynomial.C (1-e)*(W-C.old)
def blend (W : ℝ[X]) (e : ℝ) := C.base + C.delta W e*C.sheet false true

theorem degree {W : ℝ[X]} (hw : W.natDegree ≤ 8) (e : ℝ) :
    (C.blend W e).natDegree ≤ 16 := by
  have hf : C.old.natDegree ≤ 8 := natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_taylor _ _).trans_le (C.ok.deg _ _))
      ((natDegree_taylor _ _).trans_le (C.ok.deg _ _)))
  have hd : (C.delta W e).natDegree ≤ 8 :=
    (natDegree_C_mul_le _ _).trans (natDegree_sub_le_of_le hw hf)
  have hq : (C.sheet false true).natDegree ≤ 8 :=
    (natDegree_taylor _ _).trans_le (C.ok.sheet _ _).degree
  exact natDegree_add_le_of_le C.baseDegree (natDegree_mul_le.trans (Nat.add_le_add hd hq))

theorem read (W : ℝ[X]) (e t : ℝ) : (C.blend W e).eval t =
    (1-e)*C.bid W t + e*C.base.eval t := by
  rw [blend,delta,eval_add,eval_mul,eval_mul,eval_C,eval_sub,← C.old_read]
  unfold bid
  ring

theorem fixed {W : ℝ[X]} {e : ℝ} {s : Bool} {t : ℝ}
    (hs : Signed s (C.base.eval t)) (h : (C.sheet false true).eval t = 0) :
    Signed s ((C.blend W e).eval t) := by
  rwa [blend,eval_add,eval_mul,h,mul_zero,add_zero]

end
end SPR.N9.FreePin.Layout
