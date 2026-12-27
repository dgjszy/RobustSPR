import SPR.N9.RiseData.Range

/-!
# Lower estimate for the product at the peak

Concavity propagates the first low lock from one to the actual peak.
The second factor only needs the order of the two first true roots.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem end_lock (ht : lifted M) :
    1 - (Secant.low M).P < (Secant.low M).A 1 := by
  change 1 - P M / z M < Secant.pair (r M / z M) (s M / z M) (c M / z M) 1
  have hz := zp M
  have hi := sub_pos.mpr ((div_lt_one hz).mpr (cz M))
  rw [Secant.pair,mul_one,mul_one,mul_one,lt_div_iff₀ hi]
  field_simp
  linarith only [low_lock M (implies_rise M ht),
    mul_lt_mul_of_pos_right (eP M) (sub_pos.mpr (cz M))]

variable {M} (q : Secant.Peak M)

theorem y_lt : Secant.y M < z M / I M :=
  div_lt_div_of_pos_left (zp M) (ip M) (Descent.fifthRow M).hi

theorem ux : q.x < z M / I M := q.gap.trans y_lt
theorem unit : q.x < 1 := q.gap.trans (Secant.small M _)

theorem wx : 0 < 1 - P M / z M * q.x :=
  sub_pos.mpr (Secant.Low.prod q.xp (unit q).le (Secant.low M).pi)

theorem first_low (ht : lifted M) :
    1 - (Secant.low M).P * q.x < (Secant.low M).A q.x := by
  have hi := unit q
  have he := Chord9.concave q.xp hi
    (Secant.Low.prod q.xp hi.le (Secant.low M).ci)
    (by simpa only [mul_one] using (Secant.low M).ci)
    (Secant.low M).rc (Secant.low M).cs
  rw [Secant.cut,lt_div_iff₀ (sub_pos.mpr hi)] at he
  change 1 * (1 - q.x) < 1 * (Secant.low M).A q.x - q.x * (Secant.low M).A 1 at he
  linarith only [he,mul_lt_mul_of_pos_left (end_lock M ht) q.xp]

theorem peak_floor (ht : lifted M) :
    (1 - P M / z M * q.x) ^ 2 < inverseMax M * Secant.highPair M q.x := by
  have hu := (unit q).le
  have hb := single q.xp (Secant.Low.prod q.xp hu (Secant.low M).hi)
    (Secant.Low.prod q.xp hu (Secant.low M).pi) (Secant.low M).RH
  have hh : (Secant.low M).full q.x = inverseMax M * Secant.highPair M q.x := by
    rw [q.hit]
    exact Secant.reading M _
  rw [← hh,sq]
  exact mul_lt_mul (first_low q ht) hb.le (wx q) ((Secant.low M).pos q.xp hu).le

end SPR.N9.RiseData
end
