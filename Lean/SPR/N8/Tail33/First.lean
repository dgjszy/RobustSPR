import SPR.N8.Tail33.Odd

/-!
# The two extreme gains at x and the cost of moving k
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def p₁ := R.n - R.A
def cap (t : ℝ) := (R.n * (R.p₁ + t) + t - R.A) / (R.p₁ + t + (t - R.A) * R.p₁)
def floor := min R.n ((R.n + R.s) / (1 + R.m - R.s))

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)
include H

theorem ppos : 0 < R.p₁ := sub_pos.mpr H.An
theorem pmax : R.p₁ < R.n := sub_lt_self _ H.Ap
theorem pay_one : R.n ≤ R.N * R.b 1 ∨ R.cap R.k ≤ R.N * R.b 1 := by
  have h₁ := H.bmin one_pos
  rw [mul_one] at h₁
  have hn := H.np
  have hk := H.kp
  have ho := H.op
  have hp := H.ppos
  have hK := H.Kp
  have hh : R.o * (R.p₁ + R.k) ≤ R.K * R.p₁ := H.gap
  have h₂ : (R.n + R.o / R.p₁) / (1 + R.o) ≤ R.N * R.b 1 := by
    apply le_trans _ h₁
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add le_rfl
    rw [div_le_iff₀ hp]
    exact (le_mul_of_one_le_right ho.le H.k1.le).trans H.shift
  rcases le_total (R.n * R.p₁) 1 with h|h
  · left
    apply le_trans _ h₂
    rw [le_div_iff₀ (by positivity), mul_add, mul_one, add_le_add_iff_left, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h ho.le]
  · right
    refine le_trans ?_ h₂
    rw [Frame.cap, show R.n * (R.p₁ + R.k) + R.k - R.A = R.n * (R.p₁ + R.k) + R.K by
      unfold Frame.K;ring, show R.k - R.A = R.K from rfl]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)]

theorem cap_diff :
    R.cap 1 - R.cap R.k =
      R.n * (R.k - 1) * (R.n * R.p₁ - 1)/
      ((R.p₁ + 1 + (1 - R.A) * R.p₁) * (R.p₁ + R.k + (R.k - R.A) * R.p₁)) := by
  have hp := H.ppos
  have hk := H.kp
  have ha := sub_pos.mpr H.A1
  have hK := sub_pos.mpr H.Ak
  unfold Frame.cap
  field_simp
  unfold Frame.p₁
  ring

theorem cost_k :
    (1 - R.A) * (R.cap 1 - R.cap R.k) < R.z * (R.k - 1) := by
  have hp := H.ppos
  have hn := H.np
  have hk := H.kp
  have ha := sub_pos.mpr H.A1
  have hK := sub_pos.mpr H.Ak
  have hz := H.zp
  have hd : (1 - R.A) * R.n * (R.n + 1) < (R.p₁ + 1) ^ 2 := by
    unfold Frame.p₁
    linarith only [mul_pos H.Ap (sq_pos_of_pos hn), sq_nonneg (1 - R.A),
      mul_pos hn ha]
  have hh : (R.p₁ + 1) ^ 2 ≤
      (R.p₁ + 1 + (1 - R.A) * R.p₁) * (R.p₁ + R.k + (R.k - R.A) * R.p₁) := by
    rw [sq]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
    · exact (add_le_add_right H.k1.le _).trans (le_add_of_nonneg_right (by positivity))
  rw [H.cap_diff, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have h₁ : R.n * R.p₁ - 1 < R.z * (R.n + 1) := by
    unfold Frame.z
    linarith only [mul_lt_mul_of_pos_left H.pmax hn]
  have h₂ := sub_pos.mpr H.k1
  linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos (mul_pos ha hn) h₂),
    mul_lt_mul_of_pos_left (hd.trans_le hh) (mul_pos hz h₂)]

end Valid

end
end SPR.N8.Tail33
