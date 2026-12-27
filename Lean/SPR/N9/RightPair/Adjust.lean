import SPR.N9.RightPair.Base

/-!
# Effect of the second pole on the initial value and the slope
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Odd

variable (P : Span) (g Y i δ : ℝ)

def debit := (P.q-δ)*(P.q-g)/(P.q-i) +
  (δ-P.p)*(P.p-g)*(P.q-Y)/((P.p-Y)*(P.p-i))

theorem add_pole {F : Jet} {a b : ℝ} (h : Price F a b) (ha : 0 ≤ a)
    (hi : i < P.p) (hp : P.p ≤ δ) (hq : δ ≤ P.q) :
    P.gap * P.dd true (P.shift δ * F * (P.shift i)⁻¹) * (P.q-i) ≤
      ((δ-P.p)*((1-a)/P.gap) - (P.q-δ)*b -
        ((P.q-δ)/(P.q-i)+(δ-P.p)*a/(P.p-i))) * val F true := by
  have d := P.pos
  have x := sub_pos.mpr hi
  have y := sub_pos.mpr (hi.trans P.lt)
  have k := (h.mul (Price.pole P hi) ha (div_pos y x).le).apply P hp hq
  rw [val_mul,val_inv,Span.val_shift,Span.high,sq,← mul_assoc (P.shift δ)] at k
  rw [mul_assoc P.gap]
  apply le_of_mul_le_mul_left _ d
  rw [← mul_assoc P.gap _ (P.q-i),← mul_assoc P.gap,← mul_assoc P.gap]
  refine (mul_le_mul_of_nonneg_right k y.le).trans_eq ?_
  field_simp
  unfold Span.gap
  ring

end Odd

end
end SPR.N9.RightPair
