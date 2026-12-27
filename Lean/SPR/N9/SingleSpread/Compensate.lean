import SPR.N9.SingleSpread.Stretch

/-!
# Fifth quote with the shift eliminated
-/
noncomputable section
namespace SPR.N9.SingleSpread
open SingleScale SingleFifth SPR.N8
variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem improve {R : ℝ} (hR : R * (1 + shift C) ≤ (readout C).stretch) :
    let t := readout C
    t.cross * R * t.lean * (t.I * max t.firstBid t.lastBid) < t.available := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  let t := readout C
  have hp := mul_pos t.Ip (t.first_pos.trans_le (le_max_left _ t.lastBid))
  apply (mul_lt_mul_iff_left₀ (add_pos one_pos (shift_pos C))).mp
  apply lt_of_le_of_lt _ (bill C hs L h)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR t.cross_pos.le) t.lean_pos.le) hp.le
  rw [Layout.bill]
  dsimp only [t] at hh
  linarith only [hh]

theorem bound :
    let t := readout C
    t.cross * t.chargeRatio * t.lean * (t.I * max t.firstBid t.lastBid) < t.available :=
  improve C hs ((readout C).compensated (shift_pos C) (room C hs)).le

theorem above {L : ℝ} (hl : L ≤ (readout C).barrier) (hi : (readout C).i ≤ L) :
    let t := readout C
    t.cross * ((t.x - t.i) / (t.x - L)) * t.lean * (t.I * max t.firstBid t.lastBid) < t.available :=
  improve C hs ((readout C).rise_above (shift_pos C)
    ((add_le_add_left hl _).trans_lt (room C hs)) hi).le

end SPR.N9.SingleSpread
end
