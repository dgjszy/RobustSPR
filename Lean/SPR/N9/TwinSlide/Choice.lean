import SPR.N9.TwinSlide.Half

/-!
# Either far pole can pay, the other pair remains nonincreasing
-/
namespace SPR.N9.TwinSlide
noncomputable section

open SecPair RightPair Terminal
variable (P : Span) {l W R w : ℝ}

theorem either_price (hl : P.q < l) (hw : P.q < w) (hW : w ≤ W) (hlW : l ≤ W)
    (hlR : l < R) (hr : 2*w ≤ W+P.p ∨ 2*w ≤ R+P.p) :
    let T := (-P.shift l * (-P.shift R)⁻¹) * (-P.shift w * (-P.shift W)⁻¹)
    Down T ∧ Price T (1 + P.gap/(2*(W-P.q))) (1/(2*(W-P.q))) := by
  refine ⟨(far_down P hl hlR.le).mul (far_down P hw hW),?_⟩
  have hp := P.pos
  have hv := sub_pos.mpr (hw.trans_le hW)
  rcases hr with h|h
  · rw [mul_comm]
    exact Price.extra (half P hw hW h) (by positivity) (far_down P hl hlR.le)
  have e := Price.extra (half P hw hW h) (by positivity) (far_down P hl hlW)
  rw [mul_mul_mul_comm, mul_comm (-P.shift l) _,
    ← mul_mul_mul_comm] -- reassemble with the other denominator
  exact e

end
end SPR.N9.TwinSlide
