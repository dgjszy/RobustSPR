import SPR.N9.Seven.Shape

/-!
# Two readings of the same second upper root
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

variable (A : B.Source)
include A

theorem shape_a_gt : B.P.c - B.P.a < B.shape B.P.a := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.P.ar).le
  rw [B.shape_a_eq A]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right B.P.re _) (sub_pos.mpr (B.P.ab.trans B.P.bc))

theorem shape_b_lt : B.shape B.P.b < B.P.c - B.P.b := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (B.P.re.trans B.P.eb)).le
  rw [B.shape_b_eq A]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left B.P.re _) (sub_pos.mpr B.P.bc)

omit A in
theorem ratio_lt : (B.P.w - B.P.b) / (B.P.w - B.P.a) < B.P.ratio B.P.b := by
  rw [Positions.ratio,div_lt_div_iff₀ (sub_pos.mpr B.P.aw) (sub_pos.mpr (B.P.aw.trans B.P.wf))]
  linarith only [mul_pos (sub_pos.mpr B.P.ab) (sub_pos.mpr B.P.wf)]

omit A in
private theorem product {a b c d : ℝ} (h : a < b) (k : c < d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c < b * d :=
  (mul_le_mul_of_nonneg_right h.le hc).trans_lt (mul_lt_mul_of_pos_left k (ha.trans_lt h))

/-- Two readings of the same upper even root. -/
theorem chord :
    B.P.gain B.P.b * ((B.P.w - B.P.b) / (B.P.w - B.P.a)) < (B.P.c - B.P.b) / (B.P.c - B.P.a) := by
  rw [lt_div_iff₀ (sub_pos.mpr (B.P.ab.trans B.P.bc)),mul_comm _ (B.P.c - B.P.a)]
  refine lt_trans ?_ ((B.factor B.P.ab.le B.P.bw.le).trans_lt (B.shape_b_lt A))
  exact product (B.shape_a_gt A)
    (mul_lt_mul_of_pos_left B.ratio_lt (B.P.gain_pos B.P.ab.le B.P.bw.le))
    (sub_pos.mpr (B.P.ab.trans B.P.bc)).le
    (mul_pos (B.P.gain_pos B.P.ab.le B.P.bw.le)
      (div_pos (sub_pos.mpr B.P.bw) (sub_pos.mpr B.P.aw))).le

/-- Reading at w with the very same second upper root. -/
theorem toll :
    (B.P.w - B.P.η) * (B.P.c - B.P.a) * B.P.gain B.P.w / ((B.P.w - B.P.c) * (B.P.w - B.P.a)) <
    B.U A * (1 / (B.P.f - B.P.w) + 1 / (B.P.w - B.P.a)) := by
  have ha := sub_pos.mpr B.P.aw
  have hf := sub_pos.mpr B.P.wf
  have hc := sub_pos.mpr B.P.cw
  have he := sub_pos.mpr B.P.ew
  have hg := B.P.gain_pos B.P.aw.le le_rfl
  have hd := sub_pos.mpr (B.P.aw.trans B.P.wf)
  have h :
      (B.P.w - B.P.η) * ((B.P.c - B.P.a) * (B.P.gain B.P.w * B.P.ratio B.P.w)) <
      (B.P.w - B.P.c) * B.U A := by
    rw [← B.shape_w_eq A,mul_comm (B.shape _)]
    exact product (sub_lt_sub_left B.P.re _)
      ((mul_lt_mul_of_pos_right (B.shape_a_gt A)
        (mul_pos hg (B.P.ratio_pos le_rfl))).trans_le (B.factor B.P.aw.le le_rfl))
      he.le (mul_pos (sub_pos.mpr (B.P.ab.trans B.P.bc)) (mul_pos hg (B.P.ratio_pos le_rfl))).le
  unfold Positions.ratio at h
  field_simp at h ⊢
  linarith only [h]


end Stage

end
end SPR.N9.Seven

