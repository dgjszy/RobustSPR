import SPR.N9.Residues.Shape
import SPR.N9.Tilt.LogJet

/-!
# Positive products with a lower bound on their logarithmic derivative
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial Tilt
variable {t r s a b : ℝ} {P Q : ℝ[X]}

def left (a : ℝ) := C a - X
def right (a : ℝ) := X - C a

/-- The logarithmic cost of a zero to the right. -/
def rate (t a : ℝ) := 1 / (a - t)

structure Cost (P : ℝ[X]) (t r : ℝ) : Prop where
  pos : 0 < P.eval t
  bound : r * P.eval t ≤ P.derivative.eval t

namespace Cost

theorem const (t : ℝ) (h : 0 < a) : Cost (C a) t 0 := by
  constructor <;> simp [h]

theorem ahead (h : t < a) : Cost (left a) t (-rate t a) := by
  have hp := sub_pos.mpr h
  constructor
  · simpa [left] using hp
  simp only [rate,left,eval_sub,eval_X,eval_C,map_sub,derivative_C,derivative_X,
    eval_neg,eval_one,zero_sub,neg_mul,one_div_mul_cancel hp.ne',le_refl]

theorem behind (h : a < t) : Cost (right a) t (1 / (t - a)) :=
  ⟨by simpa [right] using sub_pos.mpr h,(Jet.line h.ne').value.ge⟩

theorem time (h : 0 < t) : Cost X t (1 / t) :=
  ⟨by simpa using h,(Jet.at_X h).value.ge⟩

theorem mul (p : Cost P t r) (q : Cost Q t s) : Cost (P * Q) t (r + s) := by
  constructor
  · rw [eval_mul]
    exact mul_pos p.pos q.pos
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul]
  linarith only [mul_le_mul_of_nonneg_right p.bound q.pos.le,
    mul_le_mul_of_nonneg_right q.bound p.pos.le]

theorem weaken (p : Cost P t r) (h : s ≤ r) : Cost P t s :=
  ⟨p.pos,(mul_le_mul_of_nonneg_right h p.pos.le).trans p.bound⟩

theorem add (p : Cost P t r) (q : Cost Q t r) : Cost (P + Q) t r :=
  ⟨by rw [eval_add]; exact add_pos p.pos q.pos,
    by rw [map_add,eval_add,eval_add,mul_add]; exact add_le_add p.bound q.bound⟩

theorem slope_nonneg (p : Cost P t r) (q : Jet Q t s) (hq : 0 < Q.eval t) (h : s ≤ r) :
    0 ≤ deriv (frac P Q) t := by
  have hd : HasDerivAt (frac P Q) _ t := (P.hasDerivAt t).div (Q.hasDerivAt t) q.ne
  rw [hd.deriv,q.value]
  apply div_nonneg _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (p.weaken h).bound hq.le]
end Cost

end
end SPR.N9.Residues
