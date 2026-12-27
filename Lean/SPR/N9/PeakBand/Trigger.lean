import SPR.N9.PeakBand.Extra
import SPR.N9.PeakArc.Combined

/-!
# The entire range below the third-row threshold forces a strict fall

Both early rows use the comparison at e, rather than moving out
to the second lower even root. The bound still includes equality.
-/

noncomputable section
namespace SPR.N9.PeakBand
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

def moderate : Prop :=
  J (h M) - J (e M) ≤ PeakChart.threshold q * (J (l M) - J (e M))

theorem early (hc : moderate q) {t : ℝ} (ht : J t < J (e M)) :
    J (h M) - J t < PeakChart.threshold q * (J (l M) - J t) := by
  have hθ : 1 < PeakChart.threshold q := lt_trans (by norm_num) (PeakChart.threshold_gt q)
  unfold moderate at hc
  linarith only [hc,mul_pos (sub_pos.mpr hθ) (sub_pos.mpr ht)]

theorem under (hc : moderate q) : PeakArc.value q < 1 := by
  by_contra! hg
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
  have hrc := PeakChart.strict q (rc M) tc
  have hu := sub_pos.mpr (hrc.trans (h₂.trans (hs.trans hz)))
  have hv : J (s M) ≤ J (e M) + (J (z M) - J (e M)) *
      ((J (c M) - J (r M)) / (J (z M) - J (r M))) := by
    rw [PeakArc.value, PeakChart.low,one_le_div (mul_pos (sub_pos.mpr
      (h₂.trans (hs.trans hz))) (sub_pos.mpr (hp.trans (hs.trans hz))))] at hg
    rw [← sub_le_iff_le_add', ← mul_div_assoc,le_div_iff₀ hu]
    linarith only [hg]
  have hd := third_test_at (ha.trans_lt hr) hrc h₂ h₁ hp hs hz hl hh
    hc (PeakChart.third_unconditional q) hv
  have hbe := hR.trans (he.trans he')
  have hθ := lt_trans (by norm_num : (0:ℝ) < 17/12) (PeakChart.threshold_gt q)
  exact not_paid_at hθ ha hr hb hR he he' hp h₁ h₂ hs hz hi
    (by rw [add_comm]; exact PeakChart.sum q) (displacement_cost q).le
    (at_a_at q (early q hc (hr.trans (hb.trans hbe)))) (at_b_at q (early q hc hbe)) hd hv

theorem fall (hc : moderate q) :
    (K M - z M) * (h M - l M) < (l M - z M) * (h M - s M) :=
  PeakArc.narrow q (under q hc).le

end SPR.N9.PeakBand
end
