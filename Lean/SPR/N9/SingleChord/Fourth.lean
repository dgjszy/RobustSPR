import SPR.N9.SingleChord.Charge

/-!
# Fourth contact in relative coordinates

The same positive quantity U occurs in the endpoint evaluation and in the
derivative bound. The first translation makes the derivative bound weaker.
-/
noncomputable section
namespace SPR.N9.SingleChord
open SingleScale
variable (C : Pole44.Chart)

theorem fourth_fee :
    (readout C).fee < C.rows.U * (1 / (C.π - C.w) + 1 / (C.w - C.a)) := by
  have h := margin C (C.ab.trans (C.bc.trans C.cw)) le_rfl
  rw [fourth] at h
  apply lt_trans _ C.rows.toll
  rw [← (readout C).pay_eq]
  change (1 - rel C C.η) * (rel C C.c - rel C C.a) * (readout C).margin 1 /
      ((1 - rel C C.c) * (1 - rel C C.a)) <
    (C.w - C.η) * (C.c - C.a) * C.place.gain C.w / ((C.w - C.c) * (C.w - C.a))
  generalize hh : (readout C).margin 1 = m at *
  rw [← fourth C]
  simp only [diff]
  have hw := sub_pos.mpr C.τw
  have hc := sub_pos.mpr C.cw
  have ha := sub_pos.mpr (C.ab.trans (C.bc.trans C.cw))
  have he := sub_pos.mpr (C.ηb.trans (C.bc.trans C.cw))
  have hb := sub_pos.mpr (C.ab.trans C.bc)
  field_simp
  exact h

theorem fourth_value :
    (readout C).fee < (1 + (readout C).o) * (C.rows.U / (C.ξ - C.w)) := by
  have he := one_div_lt_one_div_of_lt (sub_pos.mpr C.wξ) (sub_lt_sub_right C.ξπ C.w)
  have ha := sub_pos.mpr (C.ab.trans (C.bc.trans C.cw))
  have hg := sub_pos.mpr C.wξ
  have hf := div_lt_div_of_pos_right (sub_lt_sub_right C.ξs C.w) ha
  have ho : (readout C).o = (C.s - C.w) / (C.w - C.a) := by
    change (rel C C.s - 1) / (1 - rel C C.a) = _
    rw [← fourth C,diff,diff,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  rw [ho]
  refine (fourth_fee C).trans ((mul_lt_mul_of_pos_left (add_lt_add_left he _) C.rows.Upos).trans_le ?_)
  calc
    _ = (1 + (C.ξ - C.w) / (C.w - C.a)) * (C.rows.U / (C.ξ - C.w)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hf]) (div_pos C.rows.Upos hg).le


private theorem reciprocal (u : ℝ) (h : C.w < u) :
    1 / rel C u / (1 - 1 / rel C u) = (C.w - C.τ) / (u - C.w) := by
  have hp := (first C).symm.trans_lt (rel_mono C (C.τw.trans h))
  rw [div_div, mul_sub, mul_one, mul_one_div_cancel hp.ne', ← fourth C, diff, fourth C, one_div_div]

theorem fourth_slope :
    let t := readout C
    t.fee + (1 - t.η) * (t.κ / (1 - t.κ) + t.N / (1 - t.N)) < 2 - t.η := by
  have he := (fourth_fee C).trans C.rows.slope_cost
  change (readout C).fee < 1 - (C.w - C.η) * (1 / (C.β - C.w) + 1 / (C.ν - C.w))+
    (C.w - C.η) / C.w at he
  change (readout C).fee + (1 - rel C C.η)*
    (1 / rel C C.β / (1 - 1 / rel C C.β) + 1 / rel C C.ν / (1 - 1 / rel C C.ν)) < 2 - rel C C.η
  rw [reciprocal C _ C.wβ,reciprocal C _ C.wν]
  have ht : 1 - rel C C.η = (C.w - C.η) / (C.w - C.τ) := by rw [← fourth C,diff]
  have hp := sub_pos.mpr C.τw
  have hk := sub_pos.mpr C.wβ
  have hn := sub_pos.mpr C.wν
  have ha : (C.w - C.η) / (C.w - C.τ) * ((C.w - C.τ) / (C.β - C.w) + (C.w - C.τ) / (C.ν - C.w)) =
      (C.w - C.η) * (1 / (C.β - C.w) + 1 / (C.ν - C.w)) := by field_simp
  have hb := div_le_div_of_nonneg_left (sub_pos.mpr (C.ηb.trans (C.bc.trans C.cw))).le
    hp (sub_le_self C.w C.τp.le)
  rw [ht,ha]
  linarith only [he,hb,ht]

end SPR.N9.SingleChord
end
