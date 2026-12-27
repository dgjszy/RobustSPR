import SPR.N9.SingleRatio.Bids
import SPR.N9.SingleRatio.Return
import SPR.N9.SingleScale.Volumes
import SPR.N9.SingleScale.Pressure
import SPR.N9.SingleChord.Ceiling
import SPR.N9.SingleWindow.Boost
import SPR.N9.SingleCalc.Trace

/-!
# Necessary inequalities of a single physical diagram

All components of Laws are extracted from one Pole44 chart. No free
endpoint data or split coordinates are added to the chart.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale

/-- Contact and width inequalities in the fixed unit w−τ. -/
structure Laws (t : Layout) : Prop where
  outer : t.Outer
  pressure : t.Pressure
  volumes : t.Volumes
  budget : SingleBill.Budget t
  chord : t.σ * (1 - t.η) * (1 - t.q) <
    (1 - t.b) * (1 - t.s * t.q / t.b)
  slope : t.fee + (1 - t.η) * (t.κ / (1 - t.κ) + t.N / (1 - t.N)) < 2 - t.η
  price : t.fee * (1 - t.κ) * (1 - t.N) * (t.u + t.rebate) < (1 + t.o) * (1 + t.offset) * (t.u - 1)
  room : t.firstBid < t.β
  middle : ∀ z : ℝ, t.s < z → z < t.i →
    (z - t.r) * (z - t.s) * (1 - z * t.I) * (1 - z * (1 / t.h)) <
      t.μ * (z - t.c) * (z - 1) * t.recovery z * (1 - z * t.D)

/-- In the third contact only, the term involving the late loss can be discarded. -/
theorem physical (C : Pole44.Chart) (hs : C.row = 6) : Laws (readout C) := by
  obtain ⟨L,_,_⟩ := C.real_live hs
  let t := readout C
  refine ⟨outer C hs,pressure C hs,volumes C,SingleBill.budget C hs,?_,
    SingleChord.fourth_slope C,SingleChord.fourth_limit C hs L,
    SingleChord.room C hs L,?_⟩
  · have hh : 0 < t.loss := add_pos (sub_pos.mpr t.XD) (mul_pos t.Xp t.Hp)
    have hp := mul_pos (mul_pos (sub_pos.mpr t.bs)
      (sub_pos.mpr ((div_lt_one t.bp).mpr t.rb))) hh
    exact (t.chord (SingleChord.third C)).trans (mul_lt_mul_of_pos_left
      (sub_lt_self _ hp) (sub_pos.mpr t.bw))
  intro z hz hi
  exact t.early_product hz hi (SingleWindow.window C hs z hz hi)

end SPR.N9.SingleEnclosure
end
