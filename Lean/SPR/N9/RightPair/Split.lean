import SPR.N9.SecPair.Obstruction

/-!
# A single right divided difference detects the two interior roots
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Data

variable (P : Span)

/-- The remainder on division by the interior pole is negative.
The right divided difference sees its opposite sign. -/
theorem identity {T : Jet} {a r s δ : ℝ}
    (he : P.shift δ * T = const a * (P.shift r * P.shift s)) :
    (δ-P.p)*(P.q-δ)^2*P.dd true T = a*(δ-r)*(s-δ) := by
  have hp := congrArg (fun x => val x false) he
  have hq := congrArg (fun x => val x true) he
  have ht := congrArg (fun x => dot x true) he
  simp only [val_mul,val_const,Span.val_shift,dot_mul,dot_const,Span.dot_shift,Span.high,
    Span.low] at hp hq ht
  have hd : P.gap^2*P.dd true T =
      P.gap*dot T true - (val T true - val T false) := by
    rw [sq,mul_assoc,P.second]
    simp only [Span.aft,Span.fore,if_true,mul_sub,P.sec]
  apply mul_left_cancel₀ (sq_pos_of_pos P.pos).ne'
  rw [← mul_assoc,mul_right_comm,hd,Span.gap]
  linear_combination -(P.q-δ)^2*hp + (δ-P.p)*(P.q-P.p)*(P.q-δ)*ht -
    (δ-P.p)*(2*P.q-P.p-δ)*hq

end Data

end
end SPR.N9.RightPair
