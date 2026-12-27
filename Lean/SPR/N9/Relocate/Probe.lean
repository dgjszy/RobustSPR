import SPR.N9.Relocate.Chord

/-!
# A perturbation divisible by the actual late sheet
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

def strip : ℝ[X] :=
  Polynomial.C (C.lead true false*C.lead false true)*
    ((X-Polynomial.C C.ω)*(X-Polynomial.C C.α))*
    ((X-Polynomial.C C.i)*(X-Polynomial.C C.k))*
    ((X-Polynomial.C C.Y)*(X-Polynomial.C C.n))

theorem strip_read (t : ℝ) :
    C.strip.eval t = (C.lead true false*C.lead false true)*
      ((t-C.ω)*(t-C.α))*((t-C.i)*(t-C.k))*((t-C.Y)*(t-C.n)) := by
  simp only [strip,eval_mul,eval_C,eval_sub,eval_X]

def changeBy (g : ℝ) := C.strip * Polynomial.C (-g) *
    ((X-Polynomial.C C.v)*(X-Polynomial.C C.y))

def probe (g : ℝ) := C.base + C.changeBy g * C.sheet false true

theorem degree (g : ℝ) : (C.probe g).natDegree ≤ 16 := by
  have hs : (C.sheet false true).natDegree ≤ 8 :=
    (natDegree_taylor _ _).trans_le (C.ok.sheet _ _).degree
  have hc : (C.changeBy g).natDegree ≤ 8 := by
    unfold changeBy strip
    compute_degree!
  exact natDegree_add_le_of_le C.baseDegree
    (natDegree_mul_le.trans (Nat.add_le_add hc hs))

theorem read (g t : ℝ) :
    (C.probe g).eval t = C.base.eval t -
      C.strip.eval t * g * ((t-C.v)*(t-C.y)) * (C.sheet false true).eval t := by
  simp only [probe,changeBy,eval_add,eval_mul,eval_C,eval_sub,eval_X,mul_neg,
    neg_mul]
  rfl

theorem Fminus (t : ℝ) : (C.F false).eval t =
    C.lead true false * ((t-C.α)*(t-C.i)*(t-C.Y)*(t-C.O)) := by
  rw [F,taylor_eval,C.ok.edge_eval]
  unfold α i Y O lead
  ring

def second (t : ℝ) := (C.H false).eval t * (C.F true).eval t * (C.sheet true false).eval t

theorem base_read (t : ℝ) :
    C.base.eval t =
      C.strip.eval t * ((t-C.η)*(t-C.O)) * (C.sheet false true).eval t + C.second t := by
  have he : C.base = C.H true*C.F false*C.sheet false true +
      C.H false*C.F true*C.sheet true false := by
    apply Polynomial.funext
    intro x
    rw [base,taylor_eval,diagonal C.D false true]
    simp only [H,F,sheet,eval_add,eval_mul,taylor_eval,Bool.not_true,Bool.not_false]
  rw [he,eval_add,eval_mul,eval_mul,C.Hminus,C.Fminus,C.strip_read]
  simp only [second,eval_mul,mul_comm,mul_assoc,mul_left_comm]

theorem probe_read (g t : ℝ) :
    (C.probe g).eval t = C.strip.eval t * Q C.η C.O C.v C.y g t *
      (C.sheet false true).eval t + C.second t := by
  rw [C.read,C.base_read,Q]
  ring

end Layout

end
end SPR.N9.Relocate
