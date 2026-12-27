import SPR.N9.RightPair.Split

/-!
# A right tangent and the opposite value suffice even for a weak multiplier
-/
namespace SPR.N9.RightPair
noncomputable section


open SecPair

/-- One value at the left endpoint and a first-order contact at the right
force strict positivity. No strict decrease of the prefactor is required. -/
theorem forced (P : Span) {C T : Jet} (hc : Down C) (hs : Crosses T)
    {δ a r s : ℝ} (hp : P.p < δ) (hq : δ < P.q)
    (ha : 0 < a) (hr : r < δ) (ht : δ < s)
    (he : P.shift δ * (C*T) = const a * (P.shift r * P.shift s)) :
    0 < P.dd true T := by
  have h := (Data.identity P he).trans_gt
    (mul_pos (mul_pos ha (sub_pos.mpr hr)) (sub_pos.mpr ht))
  exact pos_of_mul_pos_right ((pos_of_mul_pos_right h
    (mul_nonneg (sub_pos.mpr hp).le (sq_pos_of_pos (sub_pos.mpr hq)).le)).trans_le (hc.bound P true hs))
    (hc.pos true).le

/-- Common numerator for a secant defect with a prescribed crossing.
This identity accepts either of the two interior true roots. -/
theorem cost (P : Span) (F : Jet) (r : ℝ) :
    P.gap^2 * P.dd true (P.shift r * F) =
    (P.q-r)*P.gap*dot F true + (r-P.p)*(val F true-val F false) := by
  have hd := P.pos
  simp only [Span.dd,Span.aft,Span.fore,Span.line,if_true,dot_mul,val_mul,
    Span.dot_shift,Span.val_shift,Span.high,Span.low]
  field_simp
  unfold Span.gap
  ring

end
end SPR.N9.RightPair
