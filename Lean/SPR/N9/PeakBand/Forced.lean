import SPR.N9.PeakBand.Reduce

/-!
# A compulsory high-root gap at every actual peak

This bound uses all four transformed rows of the same physical model.
There is no hypothesis on the location of the zero of the first contact.
-/

noncomputable section
namespace SPR.N9.PeakBand
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem costly : 17 / 12 < PeakChart.factor q := by
  have tz := PeakChart.zt q
  have he := ((ηe M).trans ((eP M).trans (Pz M))).trans tz
  rw [PeakChart.factor,lt_div_iff₀
    (mul_pos (PeakChart.pos q (PeakChart.it q)) (PeakChart.pos q he))]
  exact mul_lt_mul_of_pos_left (PeakChart.both q) (by norm_num)

/-- The projected ratio (h-z)/(L-z) must strictly exceed 17/12. -/
theorem forced :
    (17 / 12) * (J (l M) - J (z M)) < J (h M) - J (z M) := by
  by_contra! hc
  have tz := PeakChart.zt q
  have ts := (sz M).trans tz
  have tp := (Ps M).trans ts
  have te := (eP M).trans tp
  have to' := (ηe M).trans te
  have tR := (Rη M).trans to'
  have tb := (bR M).trans tR
  have tr := (rb M).trans tb
  have tc := (cP M).trans tp
  have ha : 0 ≤ J (a M) := div_nonneg M.init (PeakChart.pos q ((ar M).trans tr)).le
  have hr := PeakChart.strict q (ar M) tr
  have hb := PeakChart.strict q (rb M) tb
  have hR := PeakChart.strict q (bR M) tR
  have he := PeakChart.strict q (Rη M) to'
  have he' := PeakChart.strict q (ηe M) te
  have hp := PeakChart.strict q (eP M) tp
  have h₁ := PeakChart.strict q (R_c M) tc
  have h₂ := PeakChart.strict q (cP M) tp
  have hs := PeakChart.strict q (Ps M) ts
  have hz := PeakChart.strict q (sz M) tz
  have hi := PeakChart.strict q (zI M) (PeakChart.it q)
  have hl := PeakChart.strict q (zl M) ((lh M).trans (PeakChart.ht q))
  have hh := PeakChart.strict q (lh M) (PeakChart.ht q)
  have hk := PeakChart.strict q (lk M) (PeakChart.kt q)
  have hrc := PeakChart.strict q (rc M) tc
  have hv := fourth_test hrc (h₂.trans (hs.trans hz)) (hp.trans (hs.trans hz))
    hl hh hk (PeakChart.charge_pos q) (costly q).le hc (PeakChart.fourth q)
  have hu := third_test (ha.trans_lt hr) hrc h₂ h₁ hp hs hz hl hh
    (PeakChart.threshold_gt q).le hc (PeakChart.third_unconditional q) hv
  exact not_paid ha hr hb hR he he' hp h₁ h₂ hs hz hi (PeakChart.displacement q)
    (by rw [add_comm]; exact PeakChart.sum q) (at_a q hc) (at_b q hc) hu hv

/-- The physical inequality, including its dependence on the chosen peak. -/
theorem physical :
    17 * (l M - z M) * D (h M) < 12 * (h M - z M) * D (l M) := by
  have th := PeakChart.ht q
  have tl := (lh M).trans th
  have tz := PeakChart.zt q
  have dh := PeakChart.pos q th
  have dl := PeakChart.pos q tl
  have dz := PeakChart.pos q tz
  have hf := forced q
  rw [PeakChart.gap q tl tz,PeakChart.gap q th tz] at hf
  field_simp at hf
  linarith only [hf]

end SPR.N9.PeakBand
end
