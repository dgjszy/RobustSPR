import SPR.N8.Upper566.Transport
import SPR.N8.Upper566.First
import SPR.N8.Corridor566.Head

/-!
# Retaining the initial comparison after subtracting the first point
-/

namespace SPR.N8.Upper566

noncomputable section

namespace Reading

variable (R : Reading)

theorem sub_eq (x y : ℝ) : x - y = R.unit * (R.at' x - R.at' y) := by
  rw [← R.diff, R.back_eq]

theorem w_eq : R.at' R.w = 1 := by rw [at', ← unit, div_self R.unit_pos.ne']

theorem rel (a b c d : ℝ) :
    (a - b) / (c - d) = (R.at' a - R.at' b) / (R.at' c - R.at' d) := by
  rw [R.sub_eq a b, R.sub_eq c d, mul_div_mul_left _ _ R.unit_pos.ne']

namespace Valid

variable {R : Reading} (V : R.Valid)
include V

theorem gain {t : ℝ} (ha : R.a < t) (hw : t ≤ R.w) :
    V.scene.gain (R.at' t) ≤ V.data.gain t := by
  let P := V.data
  have ht := R.ap.trans ha
  have ht' := (R.head.trans R.ra).trans ha
  have h₀ : R.at' R.a / R.at' t < R.a / t := by
    rw [at', at', div_div_div_cancel_right₀ R.unit_pos.ne',
      div_lt_div_iff₀ (sub_pos.mpr ht') ht]
    linarith only [mul_pos R.tp (sub_pos.mpr ha)]
  have hb : (R.at' R.a / R.at' t) <
      R.a / t * ((R.h - t) / (R.h - R.a)) * ((R.d - R.a) / (R.d - t)) := by
    apply h₀.trans
    have hd : t < R.d := hw.trans_lt P.wd
    have hh := R.dx.trans R.xh
    have h₁ := sub_pos.mpr hd
    have h₂ := sub_pos.mpr (ha.trans (hd.trans hh))
    have h₃ := R.ap
    field_simp
    linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hh)]
  have hm : R.at' R.s - R.at' t > 0 := sub_pos.mpr (R.mono (hw.trans_lt R.ws))
  have hn := sub_pos.mpr (R.mono (ha.trans (hw.trans_lt R.ws)))
  have hp := sub_pos.mpr (R.mono (R.ra.trans ha))
  have hq := sub_pos.mpr (R.mono R.ra)
  change (R.at' R.s - R.at' t) / (R.at' R.s - R.at' R.a) *
      ((R.at' t - R.at' R.r) / (R.at' R.a - R.at' R.r) * (R.at' R.a / R.at' t)) ≤
    (R.s - t) / (R.s - R.a) * ((t - R.r) / (R.a - R.r) * (R.a / t) * ((R.h - t) / (R.h - R.a)) *
      ((R.d - R.a) / (R.d - t)))
  rw [R.rel R.s t, R.rel t R.r, mul_assoc _ _ ((R.d - R.a) / (R.d - t)),
    mul_assoc _ (R.a / t)]
  exact (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (show R.at' R.a / R.at' t <
      R.a / t * (((R.h - t) / (R.h - R.a)) * ((R.d - R.a) / (R.d - t))) from
    by rwa [← mul_assoc]) (div_pos hp hq))
    (div_pos hm hn)).le

theorem chord :
    V.scene.gain V.scene.b * ((1 - V.scene.b) / (1 - V.scene.a)) <
      (V.scene.c - V.scene.b) / (V.scene.c - V.scene.a) := by
  have h := V.data.chord
  change V.data.gain R.b * ((R.w - R.b) / (R.w - R.a)) < (R.c - R.b) / (R.c - R.a) at h
  have hh := (mul_le_mul_of_nonneg_right (V.gain R.ab V.data.bw.le)
    (div_pos (sub_pos.mpr V.data.bw) (sub_pos.mpr V.data.aw)).le).trans_lt h
  change V.scene.gain (R.at' R.b) * ((R.w - R.b) / (R.w - R.a)) < (R.c - R.b) / (R.c - R.a) at hh
  rw [R.rel, R.rel R.c, R.w_eq] at hh
  exact hh

end Valid
end Reading

end
end SPR.N8.Upper566
