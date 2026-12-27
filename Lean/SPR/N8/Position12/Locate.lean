import SPR.N8.Position12.Lever

/-!
# A necessary lower bound on the middle weak even root
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem seventh_value (ha : R.a = 0) (he : R.n + R.o < R.θ * (R.δ + R.o)) :
    R.n / (R.δ + R.o) < R.b R.y := by
  apply lt_trans _ (H.bmono H.np H.ny)
  rw [b, ha, add_zero, div_lt_div_iff₀ (add_pos H.δp H.op) (add_pos H.np H.op)]
  linarith only [mul_lt_mul_of_pos_right he H.np]

theorem first_shift : R.δ - R.v < R.D / R.P * (R.p - R.v) := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ H.Pp]
  unfold D P
  linarith only [mul_pos (sub_pos.mpr H.pδ) (sub_pos.mpr (H.v1.trans H.n1))]

theorem locate (h : R.Angular) (ha : R.a = 0) (he : R.n + R.o < R.θ * (R.δ + R.o)) :
    (R.n - R.h) * R.n * (R.δ - R.v) * (R.q - R.v) <
      (R.h - R.v) * (R.δ + R.o) * (R.n - R.k) * (R.q - R.n) := by
  have hn := sub_pos.mpr (H.v1.trans H.n1)
  have hk := sub_pos.mpr H.kn
  have hv := sub_pos.mpr H.vp'
  have hq := sub_pos.mpr H.vq
  have hr := sub_pos.mpr (H.ny.trans H.yq)
  have hd := add_pos H.δp H.op
  have hm := mul_pos H.gp (div_pos hn hk)
  have h₁ := mul_lt_mul_of_pos H.lower_nk (H.seventh_value ha he) hm (H.bpos H.yp)
  have h₂ := mul_lt_mul_of_pos h₁ H.lower_last (mul_pos hm (div_pos H.np hd))
    (div_pos (sub_pos.mpr H.yδ) (sub_pos.mpr H.yp'))
  have h₃ : R.g * ((R.n - R.v) / (R.n - R.k)) * (R.n / (R.δ + R.o)) * (R.δ - R.v) <
      (R.y - R.h) * R.priceY * (R.p - R.v) := by
    apply lt_trans (mul_lt_mul_of_pos_left H.first_shift (mul_pos hm (div_pos H.np hd)))
    unfold priceY
    linarith only [mul_lt_mul_of_pos_right h₂ hv]
  have h₄ := H.price_lever h
  rw [div_lt_div_iff₀ hr (mul_pos hv hq)] at h₄
  have h₅ := (mul_lt_mul_of_pos_right h₃ hq).trans (lt_of_eq_of_lt (mul_assoc _ _ _) h₄)
  unfold Frame.g at h₅
  field_simp at h₅
  linarith only [h₅]

end Valid

end
end SPR.N8.Tail33
