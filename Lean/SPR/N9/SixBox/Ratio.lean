import SPR.N9.SixBox.Cross

/-!
# Real-valued consequences of the late test
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic

theorem position {v : ℝ} {n : ℕ} (h : Lo n v) :
    Lo (quot n (unit + n)) (v / (1 + v)) := by
  have hn := nn n
  apply ((Lo.self n).div (Hi.one.add (Hi.self n)) (add_pos_of_pos_of_nonneg one_pos hn)).to
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hn)
    (add_pos_of_pos_of_nonneg one_pos h.nn)]
  linarith only [h.le]

namespace Point
variable (P : Point)
def rate := P.Y * P.x / (1 + P.Y * P.x) * (1 + P.e) *
    (1 + P.D * P.e / (1 - P.D * P.x))

theorem rate_upper (w : P.Tests) :
    P.D ≤ 1 - (1 - P.H) * (1 - P.B) * P.rate := by
  have h := w.late
  rw [rate]
  linarith only [h]

theorem allowed (w : P.Tests) : P.H < P.D * (P.p * P.r) := by
  have h := w.surplus
  rw [J,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ P.hp] at h
  linarith only [h]

theorem share (w : P.Tests) :
    1 / 2 / (P.D * (P.p * P.r)) ≤ 1 / P.J := by
  rw [J,div_mul_eq_mul_div,div_mul_eq_mul_div,div_div_eq_mul_div,one_mul,mul_assoc]
  exact div_le_div_of_nonneg_right P.half.le (P.hp.trans (P.allowed w)).le
end Point

end
end SPR.N9.SixBox
