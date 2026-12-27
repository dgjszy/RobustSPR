import SPR.N9.RightPair.Remote

/-!
# The remote linear factor, with either sign and allowing degree loss
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Price
variable (P : Span) {l W : ℝ}

theorem full (hl : P.q < l) (hW : l ≤ W) :
    Price (-P.shift l) (1 + P.gap/(2*(W-P.q))) (1/(2*(W-P.q))) := by
  have a := sub_pos.mpr hl
  have b := sub_pos.mpr (hl.trans_le hW)
  have hx : l-P.q ≤ 2*(W-P.q) := by linarith only [hW,b]
  apply (far P hl).weaken
  · rw [show (l-P.p)/(l-P.q) = 1 + P.gap/(l-P.q) by
      unfold Span.gap; field_simp; ring]
    exact add_le_add_right (div_le_div_of_nonneg_left P.pos.le a hx) _
  exact one_div_le_one_div_of_le a hx

theorem extra {G : Jet} {a b : ℝ} (h : Price G a b) (ha : 0 ≤ a)
    {R : Jet} (hr : Down R) : Price (G*R) a b := by
  simpa using h.mul (down hr) ha zero_le_one

end Price

/-- Price of a residual linear factor. A negative root or a constant can
only improve the estimate. -/
inductive Tail (P : Span) (W : ℝ) : Jet → Prop where
  | favorable (R : Jet) (hr : Down R) : Tail P W R
  | positive (r : ℝ) (hr : 2*W ≤ r) : Tail P W (-P.shift r)⁻¹

theorem Tail.price {P : Span} {l W : ℝ} {R : Jet} (hr : Tail P W R)
    (hp : 0 < P.p) (hl : P.q < l) (hW : l ≤ W) :
    Price (-P.shift l * R) (1 + P.gap/(2*(W-P.q))) (1/(2*(W-P.q))) := by
  cases hr with
  | positive r h => exact Price.tail P hl hW hp h
  | favorable R h =>
    have a := P.pos
    have b := sub_pos.mpr (hl.trans_le hW)
    exact Price.extra (Price.full P hl hW) (by positivity) h

end
end SPR.N9.RightPair
