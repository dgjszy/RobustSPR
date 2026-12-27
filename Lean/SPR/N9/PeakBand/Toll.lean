import SPR.N9.PeakBand.Trigger

/-!
# Eliminating the two high distances from the moderate case

After clearing the one remaining pole the difference is a sum of
the unused third charge and two nonnegative remainders. In particular
the normalized width cannot exceed the available low-root product.
-/

noncomputable section
namespace SPR.N9.PeakBand
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

def debit := (z M - P M - R M) / D (s M) ^ 2

theorem ratio : PeakChart.threshold q < PeakChart.factor q := by
  have tz := PeakChart.zt q
  have te := ((eP M).trans (Pz M)).trans tz
  have hp := mul_pos (PeakChart.pos q (PeakChart.it q))
    (PeakChart.pos q ((ηe M).trans te))
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (PeakChart.even q) (PeakChart.pos q te)) (by norm_num)) hp

theorem low_cost (hc : moderate q) :
    PeakChart.factor q * debit q <
      PeakArc.value q * PeakChart.threshold q * (J (z M) - J (e M)) := by
  have hh := PeakChart.ht q
  have hl := (lh M).trans hh
  have h₀ := sub_pos.mpr (PeakChart.strict q (lh M) hh)
  have h₁ := sub_pos.mpr (PeakChart.strict q (zl M) hl)
  have h₂ := sub_pos.mpr (PeakChart.strict q ((sz M).trans ((zl M).trans (lh M))) hh)
  have h₄ := sub_pos.mpr (PeakChart.strict q ((eP M).trans (Ps M))
    ((sz M).trans (PeakChart.zt q)))
  have h₅ := sub_pos.mpr (PeakChart.strict q ((zl M).trans (lh M)) hh)
  have hg := under q hc
  have hf := zero_lt_one.trans (PeakChart.factor_gt q)
  have hv : 0 < debit q := div_pos (by linarith only [total M])
    (sq_pos_of_pos (PeakChart.pos q ((sz M).trans (PeakChart.zt q))))
  have he : PeakArc.toll q * (J (h M) - J (s M)) = debit q := by
    rw [PeakArc.toll,debit,← div_div,div_mul_cancel₀ _ h₂.ne']
  have ht := PeakArc.joint q hg.le
  have hp : 0 < PeakArc.toll q := pos_of_mul_pos_left (hv.trans_eq he.symm) h₂.le
  have hq := mul_pos h₀ hp
  have hy : 0 < PeakArc.value q := pos_of_mul_pos_left
    ((mul_pos hf (add_pos h₁ hq)).trans ht) h₅.le
  have hi : PeakArc.value q * PeakChart.threshold q < PeakChart.factor q :=
    (mul_lt_of_lt_one_left (lt_trans (by norm_num) (PeakChart.threshold_gt q)) hg).trans (ratio q)
  have ha : PeakChart.factor q * debit q * (J (h M) - J (l M)) <
      PeakArc.value q * ((J (h M) - J (z M)) -
      PeakChart.threshold q * (J (l M) - J (z M))) * (J (h M) - J (s M)) := by
    rw [← he]
    linarith only [mul_lt_mul_of_pos_right ht h₂,
      mul_lt_mul_of_pos_right hi (mul_pos h₁ h₂)]
  have hb := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((mul_pos (mul_pos hf hv) h₀).trans ha) h₂.le) hy.le
  apply lt_of_mul_lt_mul_right _ h₀.le
  unfold moderate at hc
  linarith only [ha,mul_le_mul_of_nonneg_right hc (mul_pos hy h₅).le,
    mul_pos (mul_pos hy hb) h₄]

end SPR.N9.PeakBand
end
