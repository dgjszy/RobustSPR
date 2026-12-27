import SPR.N8.Tail33.Order

/-!
# Two gain bounds from the odd displacement
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem spread : R.o * (R.n + R.K) ≤ R.K * (R.n - R.A) := by
  have h := H.gap
  unfold Frame.K at h ⊢
  linarith only [h]

theorem shift : R.o * R.k ≤ (R.K - R.o) * (R.n - R.A) := by
  linarith only [H.gap]

theorem less : R.o < R.K :=
  sub_pos.mp (pos_of_mul_pos_left ((mul_pos H.op H.kp).trans_le H.shift)
    (sub_pos.mpr H.An).le)

theorem budget : R.o * R.k < (R.K - R.o) * R.n :=
  H.shift.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ H.Ap) (sub_pos.mpr H.less))

theorem small : R.o * (R.n + R.k) < R.n * R.k := by
  have h : R.K < R.k := sub_lt_self _ H.Ap
  linarith only [H.budget, mul_lt_mul_of_pos_right h H.np]

theorem sK : R.s < R.K / (R.n + R.K) := by
  have h : R.m < R.K := sub_lt_sub H.k1 H.Av
  rw [Frame.s, div_lt_div_iff₀ (add_pos H.np H.mp) (add_pos H.np H.Kp)]
  linarith only [mul_lt_mul_of_pos_left h H.np]

theorem jump : R.K / (R.n + R.K) < R.K - R.o := by
  rw [div_lt_iff₀ (add_pos H.np H.Kp)]
  have h : 1 < R.A + R.K := by rw [Frame.K, add_sub_cancel]; exact H.k1
  linarith only [H.spread, mul_lt_mul_of_pos_left h H.Kp]

theorem odd_pay : R.n + R.s < R.θ * R.N :=
  (add_lt_add_right (H.sK.trans H.jump) _).trans_le H.odd

theorem s_lt : R.s < R.D := by
  have h := H.odd_pay.trans_le (mul_le_of_le_one_left H.Np.le H.θ1)
  exact lt_sub_iff_add_lt'.mpr (h.trans H.Nd)

theorem bpos {t : ℝ} (ht : 0 < t) : 0 < R.b t :=
  div_pos (mul_pos H.θp (add_pos_of_pos_of_nonneg ht H.ap))
    (add_pos (add_pos_of_pos_of_nonneg ht H.ap) H.op)

theorem bmono {x y : ℝ} (hx : 0 < x) (h : x < y) : R.b x < R.b y := by
  have ha := H.ap
  have ho := H.op
  have hy := hx.trans h
  rw [Frame.b, Frame.b, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos H.θp (mul_pos ho (sub_pos.mpr h))]

theorem bmin {t : ℝ} (ht : 0 < t) :
    (R.n + (R.K - R.o)) * t / (t + R.o) ≤ R.N * R.b t := by
  have ha := H.ap
  have ho := H.op
  rw [Frame.b, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ R.θ * R.N * t * (t + R.a + R.o) := by gcongr; exact H.odd
    _ ≤ _ := by
      linarith only [mul_nonneg (mul_pos H.θp H.Np).le (mul_nonneg ha ho.le)]

end Valid

end
end SPR.N8.Tail33
