import SPR.N8.TailPeak.Model
import SPR.N8.TailPeak.Bend

/-!
# A coarse bound uniform in the two earlier rates
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

theorem betweenF (k : Mode) : 1 / 2 ≤ f k P.A ∧ f k P.A ≤ 1 := by
  have hd : 0 < 2*P.A-1 := by linarith only [P.Ap]
  unfold f
  split
  · norm_num
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [P.Ap]

theorem minU (k : Mode) : 2 * (P.A - 1) ^ 2 ≤ U k P.A := by
  have ht := mul_le_mul_of_nonneg_left (P.betweenF k).1 (sub_pos.mpr P.Ap).le
  unfold U minimum
  split <;> linarith only [ht,sq_nonneg (f k P.A)]

theorem maxRate (k : Mode) {z : ℝ} (hz : 1 < z) : rate k P.A z / z ^ 2 ≤ 1 := by
  have ht := zero_lt_one.trans hz
  rw [div_le_iff₀ (by positivity)]
  unfold rate
  split
  · linarith only [ht]
  obtain ⟨hu,hv⟩ := P.betweenF k
  linarith only [mul_pos (show 0 < f k P.A by linarith only [hu])
    (show 0 < 2*z-f k P.A by linarith only [hz,hv])]

theorem cap12 (i : Fin 3) {b : ℝ} (hb : 1 ≤ b) (ha : b < P.A) :
    P.cap (4 - i.val) b (b - 1) ≤ 12 + 6 * P.ℓ := by
  have ht := ha.trans P.Ap₀
  have hh := mul_pos (sub_pos.mpr ht) P.ℓp
  have he := mul_pos (sub_pos.mpr ht) (show 0 < b by linarith only [hb])
  unfold cap
  fin_cases i <;> norm_num <;> linarith only [hh,he,ht,P.ℓp]

end Point

end
end SPR.N8.TailPeak
