import SPR.N9.MeanRate.Inverse
import SPR.N9.WidthMean.Physical
import SPR.N9.PairCap.Physical

/-!
# Using both early derivatives in the same radius estimate

In the single layout the third upper root lies to the right of y.
No relative order of j and ν enters either reading.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

def flow (t : ℝ) :=
  1 / (C.d - t) + 1 / (C.x - t) + 2 / (C.γ - t) -
    4 / (C.mean4 C.r - (t - C.r))

theorem flow_upper (hs : C.row = 6) (L : Twin.Pair) {t : ℝ}
    (hr : C.r ≤ t) (hd : t < C.d) :
    (C.capture hs L).lateRate t < C.flow t := by
  obtain ⟨hh,hg,hl,hδ⟩ := C.late_order hd
  have hn := RootMean.sum_shift hr hh hg hl hδ
  have hb := one_div_lt_one_div_of_lt (sub_pos.mpr (hd.trans C.dx))
    (sub_lt_sub_right C.xβ t)
  have hj := one_div_lt_one_div_of_lt (sub_pos.mpr hg) (sub_lt_sub_right C.γj t)
  have hu := one_div_lt_one_div_of_lt (sub_pos.mpr hg) (sub_lt_sub_right C.γν t)
  change 1 / (C.d - t) - 1 / (C.h - t) + (1 / (C.j - t) - 1 / (C.l - t)) +
    (1 / (C.β - t) - 1 / (C.γ - t)) + (1 / (C.ν - t) - 1 / (C.δ - t)) < _
  unfold flow mean4
  simp only [div_eq_mul_inv] at hn hb hj hu ⊢
  linarith only [hn,hb,hj,hu]

/-- The two observed rates and the radius constraint involve the same mean. -/
theorem paired_flow (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    let D := C.capture hs L
    D.earlyRate C.a < C.flow C.a ∧ D.earlyRate C.b < C.flow C.b ∧
    (C.y - C.r) * D.baseMean C.r ^ 3 < (C.mean4 C.r ^ 2) ^ 2 ∧
    C.price4 C.r D.entryA (C.mean4 C.r) <
      C.price4 C.s D.entry (C.mean4 C.r - (C.s - C.r)) + (C.s - C.r) := by
  let D := C.capture hs L
  exact ⟨h.readings.1.trans_lt (C.flow_upper hs L C.ra.le (C.ab.trans D.bd')),
    h.readings.2.trans_lt (C.flow_upper hs L (C.ra.trans C.ab).le D.bd'),
    C.mean_floor hs L, C.four_cost hs h⟩

end
end SPR.N9.Pole44.Chart
