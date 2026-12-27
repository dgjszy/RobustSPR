import SPR.N9.Rebate.Angle

/-!
# Pay for the negative poles by the true surplus
-/
namespace SPR.N9.Rebate
noncomputable section

variable {B H S C β δ J : ℝ}

theorem saving (hd : 0 < δ) (he : δ < β) (hj : β / δ < J) (hp : 0 < B) :
    (β - δ) / (B + β) < 1 - 1 / J := by
  have hb := hd.trans he
  have h := one_div_lt_one_div_of_lt (div_pos hb hd) hj
  rw [one_div (β / δ),inv_div] at h
  have hs := div_lt_div_of_pos_left (sub_pos.mpr he) hb (lt_add_of_pos_left β hp)
  rw [sub_div β δ β,div_self hb.ne'] at hs
  linarith only [hs,h]

theorem paid (hd : 0 < δ) (he : δ < β) (hj : β / δ < J)
    (hp : 0 < H) (hb : H < B) (hs : B < S) (hc : S < C) :
    extra B H S C δ β / (C - H) < (1 - 1 / J) * ((S - H) / H) := by
  have h₁ := sub_pos.mpr (hb.trans hs)
  have h₂ := sub_pos.mpr (hs.trans hc)
  have h₃ := add_pos (hp.trans hb) (hd.trans he)
  have ht := div_pos (sub_pos.mpr he) h₃
  have hu := div_pos h₁ (add_pos hp hd)
  have e : extra B H S C δ β / (C - H) =
      (β - δ) / (B + β) * ((S - H) / (H + δ)) * ((C - B) / (C - H)) := by
    unfold extra
    ring
  rw [e]
  refine (mul_lt_of_lt_one_right (mul_pos ht hu) ((div_lt_one
    (sub_pos.mpr (hb.trans (hs.trans hc)))).mpr (sub_lt_sub_left hb _))).trans ?_
  exact mul_lt_mul (saving hd he hj (hp.trans hb))
    (div_lt_div_of_pos_left h₁ hp (lt_add_of_pos_right H hd)).le hu
      (ht.trans (saving hd he hj (hp.trans hb))).le

end
end SPR.N9.Rebate
