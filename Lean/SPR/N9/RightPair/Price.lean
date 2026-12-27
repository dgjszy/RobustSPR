import SPR.N9.RightPair.Obstruction
import SPR.N9.SecPair.Factors

/-!
# Multiplicative lower bounds on both the decline and the terminal slope
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

/-- Relative value at the other node and negative relative derivative.
There is no hypothesis on the derivative at the first node. -/
structure Price (F : Jet) (a b : ℝ) : Prop where
  pos : 0 < val F true
  first : a * val F true ≤ val F false
  last : dot F true ≤ -(b * val F true)

namespace Price

variable {F G : Jet} {a b c d : ℝ} (H : Price F a b)

theorem down (h : Down F) : Price F 1 0 :=
  ⟨h.pos true, by simpa using h.falls, by simpa using h.slope true⟩

include H

theorem weaken (h : c ≤ a) (k : d ≤ b) : Price F c d :=
  ⟨H.pos,(mul_le_mul_of_nonneg_right h H.pos.le).trans H.first,
    H.last.trans (neg_le_neg (mul_le_mul_of_nonneg_right k H.pos.le))⟩

theorem mul (K : Price G c d) (ha : 0 ≤ a) (hc : 0 ≤ c) : Price (F*G) (a*c) (b+d) := by
  refine ⟨mul_pos H.pos K.pos,?_,?_⟩
  · rw [val_mul,val_mul,mul_mul_mul_comm]
    exact mul_le_mul H.first K.first (mul_nonneg hc K.pos.le)
      ((mul_nonneg ha H.pos.le).trans H.first)
  rw [dot_mul,val_mul]
  linarith only [mul_le_mul_of_nonneg_left K.last H.pos.le,
    mul_le_mul_of_nonneg_right H.last K.pos.le]

theorem apply (P : Span) {r : ℝ} (hp : P.p ≤ r) (hq : r ≤ P.q) :
    P.gap^2 * P.dd true (P.shift r * F) ≤
      ((r-P.p)*(1-a) - (P.q-r)*P.gap*b) * val F true := by
  rw [cost]
  linarith only [mul_le_mul_of_nonneg_left H.last
    (mul_nonneg (sub_nonneg.mpr hq) P.pos.le),
    mul_le_mul_of_nonneg_left H.first (sub_nonneg.mpr hp)]

end Price

end
end SPR.N9.RightPair
