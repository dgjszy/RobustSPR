import SPR.N9.SingleChord.Odd

/-!
# The displacement and the reserve in units of the fourth contact
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def rebate := (1 - t.η) / (t.u + 1 - t.η)
def offset := (t.s - t.η) * (t.u - t.η) / (t.s + t.u - t.η)
def supplement := (t.s - t.η) / (2 * t.s)

theorem eu : t.η < t.u := t.ew.trans t.up
theorem es : t.η < t.s := t.ew.trans t.ws

theorem rebate_pos : 0 < t.rebate :=
  div_pos (sub_pos.mpr t.ew) (by linarith only [t.eu])
theorem offset_pos : 0 < t.offset :=
  div_pos (mul_pos (sub_pos.mpr t.es) (sub_pos.mpr t.eu))
    (by linarith only [t.eu,t.sp])
theorem supplement_pos : 0 < t.supplement :=
  div_pos (sub_pos.mpr t.es) (by linarith only [t.sp])

theorem gap {e z : ℝ} (hp : 0 < e) (hw : 1 < z) (hs : z < t.s)
    (he : e * (z + t.u - t.η) < (z - t.η) * (t.u - t.η)) :
    t.rebate < z - t.η - e ∧ e < t.offset := by
  have hu := sub_pos.mpr t.eu
  have hw' := sub_pos.mpr hw
  have hz : 0 < z + t.u - t.η := by linarith only [hu,hw]
  constructor
  · have hh : (z - t.η - e) * (z + t.u - t.η) > z * (z - t.η) := by linarith only [he]
    rw [rebate,div_lt_iff₀ (show 0 < t.u + 1 - t.η by linarith only [hu])]
    linarith only [hh,hw',mul_pos hw' hp]
  · have hq : e < t.u - t.η := by
      apply (mul_lt_mul_iff_left₀ hz).mp
      linarith only [he,mul_pos (zero_lt_one.trans t.up) hu]
    rw [offset,lt_div_iff₀ (show 0 < t.s + t.u - t.η by linarith only [hu,t.sp])]
    linarith only [he,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hq)]

theorem limit : t.offset < t.supplement * t.u := by
  rw [offset,supplement,div_mul_eq_mul_div,div_lt_div_iff₀
    (show 0 < t.s + t.u - t.η by linarith only [t.sp,t.eu])
    (show 0 < 2 * t.s by linarith only [t.sp])]
  have ha := mul_pos (sub_pos.mpr t.su) (sub_pos.mpr t.eu)
  linarith only [mul_pos (sub_pos.mpr t.es) (add_pos ha (mul_pos t.sp t.ep))]

end SPR.N9.SingleScale.Layout
end
