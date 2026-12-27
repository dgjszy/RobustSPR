import SPR.N9.RentDrop.Square
import SPR.N9.Origin115.Free

/-!
# Removing the late gain from the two observed early readings

The cost at the first mark and the two upper prices are computed
before any comparison with the fifth mark.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop

variable (D : Frame)

def entryA := D.short D.a * ((D.a - D.ρ) / (D.a - D.η))

theorem Live.pay_a {D : Frame} (h : D.Live) : D.cash D.a = D.entryA := by
  have he := h.short_eq D.athe D.ab'.le D.aρ.ne (by simp [P])
  rw [entryA,he,cash,mul_assoc]
  have hr := sub_ne_zero.mpr D.aρ.ne
  have ht := sub_ne_zero.mpr (D.aρ.trans D.ρη).ne
  field_simp

def due (v : ℝ) := D.entryA + scale D.τ D.a D.b v * (D.entryA - D.entry)

/-- The upper bound uses v in both distances and h in the refund. -/
structure Charged (v : ℝ) : Prop where
  earlier : D.i < v
  floor : D.entryA < D.due v
  ceiling : D.due v < D.startBound
  half_gap : D.entryA < D.entry * ratio D.a D.b v ^ 2 * half D.a D.b D.h

theorem Live.charge_at {D : Frame} (h : D.Live) {A : Width115.Axis} {o v : ℝ}
    (hm : D.Matches A o) (hi : D.i < v) (hd : v < D.d)
    (he : D.δ + D.a < 2 * D.j) : D.Charged v := by
  have hv := D.bc.trans (D.cπ.trans (D.πi.trans hi))
  have hb := D.bridge hv hd.le
  have hp := D.two_power hv hd he
  have hg : D.cash D.τ < D.startBound := by
    rw [h.pay_first,startBound]
    exact mul_lt_mul_of_pos_left hm.spend D.initial_pos
  refine ⟨hi,?_,?_,?_⟩
  · rw [due,← h.pay_a,entry,← h.pay_b]
    exact lt_add_of_pos_right _ (mul_pos
      (mul_pos (div_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.ab'))
        (div_pos (sub_pos.mpr hv) (sub_pos.mpr (D.τb.trans hv)))) (sub_pos.mpr hb.right))
  · rw [due,← h.pay_a,entry,← h.pay_b]
    linarith only [hb.cost,hg]
  rw [← h.pay_a,entry,← h.pay_b]
  exact hp

end
end SPR.N9.Twelve.Frame
