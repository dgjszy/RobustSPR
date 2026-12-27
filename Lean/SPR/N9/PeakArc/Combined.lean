import SPR.N9.PeakArc.Gate

/-!
# Paying for the even-width correction with the fifth secant

The physical upper bound on K-z removes that root from the fourth
test. The correction must use d_s twice in image coordinates.
-/

noncomputable section
namespace SPR.N9.PeakArc
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)
local notation "J" => image q
local notation "D" => den q

def toll := (z M - P M - R M) / (D (s M) ^ 2 * (J (h M) - J (s M)))

def value :=
  PeakChart.low (J (r M)) (J (c M)) (J (s M)) (J (e M)) (J (z M))

theorem replace (ht : trigger q) :
    (J (h M) - J (l M)) * toll q <
    PeakChart.charge q / (J (K M) - J (z M)) * (J (l M) - J (z M)) := by
  have th := PeakChart.ht q
  have tl := (lh M).trans th
  have tz := PeakChart.zt q
  have ts := (sz M).trans tz
  have tk := PeakChart.kt q
  have ds := PeakChart.pos q ts
  have dh := PeakChart.pos q th
  have dz := PeakChart.pos q tz
  have dl := PeakChart.pos q tl
  have dk := PeakChart.pos q tk
  have hs := sub_pos.mpr (((sz M).trans (zl M)).trans (lh M))
  have hk := sub_pos.mpr (E M).ik
  have hn : 0 < z M - P M - R M := by linarith only [total M]
  rw [toll,PeakChart.charge,PeakChart.gap q th tl,PeakChart.gap q th ts,
    PeakChart.gap q tk tz,PeakChart.gap q tl tz]
  field_simp
  linarith only [narrow q ht]

/-- The entire correction is expressed using the first two true
upper even roots, the true reference root and the weak roots. -/
theorem joint (ht : trigger q) :
    PeakChart.factor q * ((J (l M) - J (z M)) + (J (h M) - J (l M)) * toll q) <
      value q * (J (h M) - J (z M)) := by
  have hh := PeakChart.fourth q
  have hc := PeakChart.factor_gt q
  have hf := zero_lt_one.trans hc
  have hz := sub_pos.mpr (PeakChart.strict q ((zl M).trans (lh M)) (PeakChart.ht q))
  have hu := (min_lt_iff.mp hh).resolve_left (not_lt.mpr ht)
  rw [PeakChart.high, ← mul_div_assoc,div_lt_iff₀ hz] at hu
  unfold value
  linarith only [hu,mul_lt_mul_of_pos_left (replace q ht) hf]

theorem strict_fee (ht : trigger q) : PeakChart.factor q * toll q < value q := by
  have hc : value q ≤ 1 := ht
  have hl := PeakChart.strict q (zl M) ((lh M).trans (PeakChart.ht q))
  have hh := PeakChart.strict q (lh M) (PeakChart.ht q)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hh).le
  linarith only [joint q ht,mul_pos (sub_pos.mpr (hc.trans_lt (PeakChart.factor_gt q)))
    (sub_pos.mpr hl)]

end SPR.N9.PeakArc
end
