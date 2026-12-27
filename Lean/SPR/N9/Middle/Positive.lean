import SPR.N9.Middle.Scale

/-!
# The conservative point is strictly positive at either scale
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

open Quiet

theorem scaled_lower {R : ℝ} (h : P.Span R) :
    (P.p + P.b) * ((R + P.q) * (P.q + P.b * P.h / R)) ≤
      P.mD R * (P.q + P.h) ^ 2 := by
  have hr := h.pos
  have hp := P.pp
  have hq := P.qp
  have hw := certified check_zero (div_pos hp hr) (div_lt_div_of_pos_right P.pq hr)
    (div_pos P.bp hr) (div_lt_div_of_pos_right P.bh hr)
    ((le_div_iff₀ hr).mpr (by linarith only [h.high])) ((div_le_one hr).mpr h.low)
  norm_num only [raw,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,↓reduceIte] at hw
  simp only [↓reduceIte] at hw
  field_simp at hw
  rw [zero_mul] at hw
  have hw' := nonneg_of_mul_nonneg_right hw hp
  rw [mD,mG]
  field_simp
  linarith only [hw']

theorem Ridge.mZ_pos {P : Data} (g : P.Ridge) {R : ℝ} (h : P.Span R) : 0 < P.mZ R := by
  have hr := h.pos
  have hy : P.Y < 1 / R := g.gain_lt.trans_le
    ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact h.gain))
  have he := mul_lt_mul_of_pos_left hy (mul_pos P.bp P.hp)
  rw [mul_one_div] at he
  have hf := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (add_lt_add_right he P.q)
    (add_pos hr P.qp)) (add_pos P.pp P.bp)
  have hh : (P.p + P.b) * P.mT R < P.mD R := by
    rw [mT,← mul_div_assoc,div_lt_iff₀ (pow_pos (add_pos P.qp P.hp) 2)]
    exact hf.trans_le (P.scaled_lower h)
  rw [mZ,sub_pos,div_lt_iff₀ (P.mDp hr),mul_assoc]
  exact mul_lt_mul_of_pos_left hh P.pp

end
end SPR.N9.Plane.Data
