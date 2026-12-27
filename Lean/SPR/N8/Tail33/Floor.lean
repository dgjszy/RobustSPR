import SPR.N8.Tail33.First

/-!
# Using the lower odd amplitude at the sixth contact
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem sm : R.s < R.m :=
  (div_lt_iff₀ (add_pos H.np H.mp)).mpr
    (lt_mul_of_one_lt_right H.mp (H.n1.trans (lt_add_of_pos_right _ H.mp)))

theorem price_floor : R.m * R.floor ≤ (1 - R.A) * R.cap 1 := by
  let t := 1 - R.A
  have ht : 0 < t := sub_pos.mpr H.A1
  have hm := H.mp
  have hn := H.np
  have hf : R.cap 1 = (R.n ^ 2 + (R.n + 1) * t) / (R.n + R.n * t + t ^ 2) := by
    have hp := H.ppos
    have ha := sub_pos.mpr H.A1
    rw [Frame.cap]
    field_simp
    unfold Frame.p₁
    dsimp [t]
    ring
  have hs : (R.n + R.s) / (1 + R.m - R.s) =
    (R.n ^ 2 + (R.n + 1) * R.m) / (R.n + R.n * R.m + R.m ^ 2) := by
    rw [div_eq_div_iff (by linarith only [H.sm] : 0 < 1 + R.m - R.s).ne'
      (by positivity : 0 < R.n + R.n * R.m + R.m ^ 2).ne']
    unfold Frame.s
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le).trans
  rw [hs, hf]
  change _ ≤ t * _
  have he : 0 < t - R.m := sub_pos.mpr (sub_lt_sub_left H.Av _)
  field_simp
  linarith only [mul_pos he
    (show 0 < R.n ^ 3 + R.n * (R.n + 1) * (t + R.m) + R.n * t * R.m by positivity)]

theorem floor_pos : 0 < R.floor :=
  lt_min H.np (div_pos (add_pos H.np H.sp) (by linarith only [H.sm]))

/-- The price estimate pays the loss from k>1 with the surplus at Y. -/
theorem unit_pay :
    R.m * R.floor < R.z * (R.k - 1) + (1 - R.A) * (R.N * R.b 1) := by
  have ha := sub_pos.mpr H.A1
  rcases H.pay_one with h|h
  · have hm : R.m < 1 - R.A := sub_lt_sub_left H.Av _
    exact ((mul_lt_mul_of_pos_right hm H.floor_pos).trans_le
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h) ha.le)).trans
        (lt_add_of_pos_left _ (mul_pos H.zp (sub_pos.mpr H.k1)))
  · linarith only [H.price_floor, H.cost_k, mul_le_mul_of_nonneg_left h ha.le]

end Valid

end
end SPR.N8.Tail33
