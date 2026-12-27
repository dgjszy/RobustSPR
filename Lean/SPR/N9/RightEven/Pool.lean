import SPR.N9.RightEven.Weights

/-!
# Sum the ordinary even-width payments without replacing the share
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair PairJet TwinFee RightPair

namespace Frame
variable (P : Frame)

theorem positive {G : Jet} {k j : ℝ} (h : Quote P.toSpan G k j) : 0 < P.fee k j := by
  have hu := P.Up
  have hv := sub_pos.mpr P.Yp
  have hb := P.Bp
  have hw := sub_pos.mpr P.pN
  have hx := h.under P.Yp
  have hd := P.pos
  have hc : 0 ≤ 1 / (P.p - P.Y) + P.U / (P.p - P.Y) * j - (1 / P.U + k) :=
    sub_nonneg.mpr hx.rise
  have hp := h.slope
  have hj := h.sec
  unfold fee toll
  positivity

def cost (z : ℝ) := (1 - z) * (P.h * P.L / P.q) * P.fee P.k₀ P.j₀ +
  z * (P.fee P.k₁ P.j₁ / (P.V * P.aggregate))

theorem pool {L : Rates} {r : ℝ} (h : P.Balance L r) :
    P.cost (P.weight L r) * (P.q * r) ≤
      L.a * P.fee P.k₀ P.j₀ + (L.b + L.c / (P.q - P.α)) *
        P.fee P.k₁ P.j₁ / P.V := by
  have hq := P.qp
  have hv := P.Vp
  have hr := h.pos
  have ha := P.ap
  rw [cost,add_mul]
  apply add_le_add
  · refine le_of_eq (Eq.trans ?_ (congrArg (· * P.fee P.k₀ P.j₀) h.split))
    field_simp
  unfold weight
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.pair (P.positive P.more).le]

theorem paid {L : Rates} {r S : ℝ} (h : P.Balance L r)
    {R : Jet} (hr : Down R) (hc : P.compatible R r S) (hs : 0 ≤ S) :
    P.dd true (P.packet R L) ≤ -(P.cost (P.weight L r) * S / P.V / P.U) := by
  refine (P.due hr L).trans ?_
  rw [P.normalize hc h.pos]
  refine (mul_le_mul_of_nonneg_right (neg_le_neg (P.pool h))
    (div_nonneg hs (mul_pos (mul_pos (mul_pos P.Up P.Vp) P.qp) h.pos).le)).trans_eq ?_
  have hq := P.qp
  have hv := P.Vp
  have hu := P.Up
  have hh := h.pos
  field_simp

end Frame

end
end SPR.N9.RightEven
