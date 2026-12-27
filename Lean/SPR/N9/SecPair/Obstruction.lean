import SPR.N9.SecPair.Bound

/-!
# A quadratic cannot have both prescribed tangent lines
-/
namespace SPR.N9.SecPair
noncomputable section

namespace Span
variable (P : Span)

theorem different {δ : ℝ} (hp : P.p < δ) (hq : δ < P.q)
    {F : Jet} (hf : ∀ b, P.dd b F < 0) :
    P.dd true (P.shift δ * F) < P.dd false (P.shift δ * F) := by
  rw [P.dd_alt false,mul_comm (P.shift δ) F,P.dd_linear true]
  exact (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (hf true)
    (sub_pos.mpr hq))).trans (lt_add_of_pos_left _ (mul_pos_of_neg_of_neg
      (sub_neg.mpr hp) (hf false)))

theorem quadratic (b : Bool) (a r s : ℝ) :
    P.dd b (const a * (P.shift r * P.shift s)) = a := by
  simp [dd_scalar,dd_linear]

theorem obstruct {C T : Jet} (hc : Down C) (hs : val C true < val C false)
    (hl : val T false < 0) (hr : 0 < val T true)
    (ht : ∀ b, P.dd b T ≤ 0) {δ : ℝ} (hp : P.p < δ) (hq : δ < P.q)
    {a r s : ℝ} (he : P.shift δ * (C*T) = const a * (P.shift r * P.shift s)) : False := by
  have h (b : Bool) : P.dd b (C*T) < 0 :=
    (hc.strict P b hs hl hr).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (hc.pos b).le (ht b))
  have lt := P.different hp hq h
  rw [he,P.quadratic,P.quadratic] at lt
  exact (lt_irrefl _ lt)

end Span

end
end SPR.N9.SecPair
