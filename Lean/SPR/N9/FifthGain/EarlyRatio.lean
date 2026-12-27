import SPR.N9.FifthGain.Moving

/-!
# Retain the moving even gain in the second price

The two improving factors come from different widths. First keep the
odd gap and the moving gain, then bound the latter by its low estimate.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem gain_identity {t : ℝ} (ht : t < z M) :
    highEven M t * (z M - t) = lowEven M t * (V M t * (P M - t)) := by
  have hh := ht.trans (E M).ik
  have hk : 0 < K M - t := sub_pos.mpr hh
  have hn := sub_pos.mpr (hh.trans (kn M))
  rw [highEven,lowEven,V]
  field_simp [(E M).κp.ne']

theorem ψ_b (ht : lifted M) : ψ M (b M) < commonFee M (b M) := by
  have hl := (bz M).trans (zl M)
  have hv := sub_pos.mpr hl
  have hf := sub_pos.mpr (fl M)
  have ha : (l M - b M) * (l M - f M) ≤ highResidue M :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (ab M).le _) hf.le).trans ht
  have hb := (bz M).trans ((ig M).trans (gf M))
  have hm : ψ M (b M) ≤ ψ M (f M) := by
    rw [ψ_eval M hl,ψ_eval M (fl M)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha (sub_pos.mpr hb).le]
  have hq := hm.trans_lt
    (lt_mul_of_one_lt_left (ψ_pos M (fl M)) (rising M (implies_rise M ht)).1)
  exact hq.trans ((after M).trans (common_decreasing M hb le_rfl).2)

theorem left_pos : 0 < leftB M (b M) :=
  mul_pos (mul_pos (tp M 1 (by decide)) (sub_pos.mpr (bc M)))
    (sub_pos.mpr ((bR M).trans (Rη M)))

theorem right_pos : 0 < rightB M (b M) :=
  mul_pos (mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M))) (sub_pos.mpr (bR M))

theorem sharp_b (ht : lifted M) :
    leftB M (b M) * (p M - b M + (e M - η M)) <
      rightB M (b M) * (V M (b M) * (P M - b M)) := by
  have hb : 0 < b M := tp M 1 (by decide)
  have ha := (bR M).trans (Rη M)
  have hg := (bz M).trans ((ig M).trans ((H M).si.trans ((H M).ik.trans (H M).kg)))
  have hd := mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans (H M).gd))
  have hp := ψ_pos M ((bz M).trans (zl M))
  have hl := (low_step M (bR M)).1.trans (low_step M (bR M)).2
  have hv := ((up_step M ha).1.trans ((up_step M ha).2.trans (triple M hb.le ha)))
  have h₁ := mul_lt_mul_of_pos_right (ψ_b M ht)
    (mul_pos (left_pos M) (mul_pos hl hv))
  have h₂ := mul_lt_mul_of_pos_left (odd_charge M hb.le ha)
    (mul_pos hp (mul_pos (left_pos M) hl))
  have he := second_value M
  have hi := congrArg (fun x : ℝ => rightB M (b M) * ψ M (b M) * x *
    ((g M - b M) * (d M - b M))) (gain_identity M (bz M))
  unfold discountAt at he
  apply lt_of_mul_lt_mul_left _ (mul_pos hp (mul_pos hl hd)).le
  linarith only [h₁,h₂,he,hi]

theorem scaled_b (ht : lifted M) :
    leftB M (b M) * P M * (z M - b M) <
      rightB M (b M) * (P M - b M) * z M := by
  have hp := (tp M 1 (by decide)).trans ((bR M).trans (E M).rs)
  have hu := (sub_lt_sub_right (ig M) (b M)).trans
    (lt_add_of_pos_right _ (sub_pos.mpr (ηe M)))
  have h₁ := (mul_lt_mul_of_pos_left hu (left_pos M)).trans (sharp_b M ht)
  linarith only [mul_lt_mul_of_pos_right h₁ hp,
    mul_lt_mul_of_pos_left (early_cap M)
      (mul_pos (right_pos M) (sub_pos.mpr ((bR M).trans (E M).rs)))]

end SPR.N9.FifthGain
end
