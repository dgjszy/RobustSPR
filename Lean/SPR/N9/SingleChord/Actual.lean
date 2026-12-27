import SPR.N9.SingleChord.Secant

/-!
# The early chord in true physical units

The factor a / y improves strictly when measured before moving τ to zero.
The correction is used only at y=b and y=w.
-/
noncomputable section
namespace SPR.N9.SingleChord
open SingleScale SPR.N8

variable (C : Pole44.Chart)

theorem margin {y : ℝ} (hy : C.a < y) (hw : y ≤ C.w) :
    (readout C).margin (rel C y) < C.place.gain y := by
  have ht := (rel_mono C).monotone hw
  rw [fourth] at ht
  apply lt_of_le_of_lt ((readout C).compare (rel_mono C hy) ht)
  change (rel C C.s - rel C y) / (rel C C.s - rel C C.a)*
    ((rel C y - rel C C.r) / (rel C C.a - rel C C.r) * (rel C C.a / rel C y)*
      ((rel C C.h - rel C y) / (rel C C.h - rel C C.a))*
      ((rel C C.d - rel C C.a) / (rel C C.d - rel C y))) <
    (C.s - y) / (C.s - C.a) * ((y - C.r) / (C.a - C.r) * (C.a / y)*
      ((C.h - y) / (C.h - C.a)) * ((C.d - C.a) / (C.d - y)))
  simp only [diff]; simp only [rel, div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  have hs := hw.trans_lt C.ws
  have hd := hs.trans C.sd
  have hh := hd.trans C.dh
  have hf : (C.a - C.τ) / (y - C.τ) < C.a / y := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (C.τa.trans hy)) (C.τp.trans (C.τa.trans hy))]
    linarith only [mul_pos C.τp (sub_pos.mpr hy)]
  have hu := mul_lt_mul_of_pos_left hf
    (div_pos (sub_pos.mpr (C.ra.trans hy)) (sub_pos.mpr C.ra))
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hu
      (div_pos (sub_pos.mpr hh) (sub_pos.mpr (hy.trans hh))))
      (div_pos (sub_pos.mpr (hy.trans hd)) (sub_pos.mpr hd)))
    (div_pos (sub_pos.mpr hs) (sub_pos.mpr (hy.trans hs)))

/-- Only the third contact is used here besides the first of the pair. -/
theorem third :
    let t := readout C
    t.margin t.b * ((1 - t.b) / (1 - t.a)) < (t.c - t.b) / (t.c - t.a) := by
  have he := (mul_lt_mul_of_pos_right (margin C C.ab (C.bc.trans C.cw).le)
    (div_pos (sub_pos.mpr (C.bc.trans C.cw)) (sub_pos.mpr (C.ab.trans
      (C.bc.trans C.cw))))).trans C.rows.chord
  change (readout C).margin (rel C C.b) * ((1 - rel C C.b) / (1 - rel C C.a)) <
    (rel C C.c - rel C C.b) / (rel C C.c - rel C C.a)
  rw [← fourth C]
  simp only [diff, div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  exact he

end SPR.N9.SingleChord
end
