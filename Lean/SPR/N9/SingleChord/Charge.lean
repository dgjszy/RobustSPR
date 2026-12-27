import SPR.N9.SingleChord.Actual

/-!
# A common price for the third and fourth readings
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout

variable (t : Layout)

def overhead := (1 - t.r) / (1 - t.q) * t.amplification 1
def fee := t.o * t.overhead / t.σ

theorem amplifies {z : ℝ} (hz : t.a < z) (ht : z ≤ 1) :
    1 + (z - t.a) * t.loss ≤ t.amplification z := by
  have hp := mul_pos (sub_pos.mpr hz) t.loss_pos
  have hv := (mul_le_mul_of_nonneg_right ht t.Xp.le).trans_lt
    (by rw [one_mul]; exact t.X1)
  unfold amplification
  apply add_le_add (le_refl _)
  rw [le_div_iff₀ (sub_pos.mpr hv)]
  exact mul_le_of_le_one_right hp.le (sub_le_self _ (mul_pos (t.ap.trans hz) t.Xp).le)

theorem amp_pos : 0 < t.amplification 1 :=
  (add_pos one_pos (mul_pos (sub_pos.mpr t.aw) t.loss_pos)).trans_le
    (t.amplifies t.aw le_rfl)

theorem overhead_pos : 0 < t.overhead :=
  mul_pos (div_pos (sub_pos.mpr t.rw) (sub_pos.mpr t.q1)) t.amp_pos

theorem fee_pos : 0 < t.fee := div_pos (mul_pos t.op t.overhead_pos) t.sigp

theorem pay_eq :
    (1 - t.η) * (t.c - t.a) * t.margin 1 / ((1 - t.c) * (1 - t.a)) = t.fee := by
  have hr := sub_pos.mpr t.ra
  have hs := sub_pos.mpr (t.ab.trans t.bs)
  have ha := sub_pos.mpr t.aw
  have hb := sub_pos.mpr (t.ab.trans t.bc)
  have hc := sub_pos.mpr t.cw
  have he := sub_pos.mpr t.ew
  have hh := t.ap
  have hm := sub_pos.mpr t.q1
  rw [fee,o,overhead,σ,margin]
  field_simp
  unfold q
  field_simp

theorem chord_raw
    (he : t.margin t.b * ((1 - t.b) / (1 - t.a)) < (t.c - t.b) / (t.c - t.a)) :
    (t.s - t.b) * (t.b - t.r) * t.a * (1 + (t.b - t.a) * t.loss) * (1 - t.b) * (t.c - t.a) <
      (t.s - t.a) * (t.a - t.r) * t.b * (1 - t.a) * (t.c - t.b) := by
  have hh := t.amplifies t.ab t.bw.le
  have ha := sub_pos.mpr (t.ab.trans t.bs)
  have hv := sub_pos.mpr t.ra
  have hb := t.bp
  have hs := sub_pos.mpr t.bs
  have hr := sub_pos.mpr t.rb
  have hx := sub_pos.mpr t.bw
  have hc := sub_pos.mpr (t.ab.trans t.bc)
  have hu := sub_pos.mpr t.aw
  rw [margin] at he
  field_simp at he
  linarith only [he,mul_le_mul_of_nonneg_right hh
    (mul_pos (mul_pos (mul_pos (mul_pos hs hr) t.ap) hx) hc).le]

theorem chord
    (he : t.margin t.b * ((1 - t.b) / (1 - t.a)) < (t.c - t.b) / (t.c - t.a)) :
    t.σ * (1 - t.η) * (1 - t.q) <
      (1 - t.b) * (1 - t.s * t.q / t.b - (t.s - t.b) * (1 - t.r / t.b) * t.loss) := by
  have hh := t.chord_raw he
  have ha := t.ap
  have hb := t.bp
  have hu := sub_pos.mpr (t.ab.trans t.bc)
  have ht := sub_pos.mpr t.ew
  unfold σ q
  field_simp
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr t.ab)).mp
  linarith only [hh]

end SPR.N9.SingleScale.Layout
end
