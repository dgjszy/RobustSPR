import SPR.N9.PeakChart.Fourth
import SPR.N9.PeakChart.ThirdCut

/-!
# The true third charge without the third position

The cross product from the two contacts of the same corner is invariant
under the peak map. Only the upper bound on the product of the two
simple ratios varies between the two conclusions.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

def threshold := 17 / 12 * (D (e M) * D (z M)) / (D (I M) * D (η M))

theorem threshold_gt : 17/12 < threshold q := by
  have ho := pos q ((ηe M).trans ((eP M).trans ((Pz M).trans (zt q))))
  rw [threshold,lt_div_iff₀ (mul_pos (pos q (it q)) ho)]
  exact mul_lt_mul_of_pos_left (odd q) (by norm_num)

theorem transported :
    (J (s M) - J (u M)) * (J (h M) - J (u M)) * (J (z M) - J (e M)) * (J (l M) - J (e M)) <
    (J (z M) - J (u M)) * (J (l M) - J (u M)) * (J (h M) - J (e M)) * (J (s M) - J (e M)) := by
  have th := ht q
  have tl := (lh M).trans th
  have tz := zt q
  have ts := (sz M).trans tz
  have te := (eP M).trans ((Pz M).trans tz)
  have tu := (uz M).trans tz
  have dh := pos q th
  have dl := pos q tl
  have ds := pos q ts
  have de := pos q te
  have du := pos q tu
  have dz := pos q tz
  rw [gap q ts tu,gap q th tu,gap q tz te,gap q tl te,
    gap q tz tu,gap q tl tu,gap q th te,gap q ts te]
  field_simp
  exact (strengthen M).1

def test (m : ℝ) : Prop :=
  threshold q * J (s M) * (J (z M) - J (e M)) * (J (l M) - J (e M)) <
    (J (s M) - J (r M)) * m * (J (h M) - J (e M)) * (J (s M) - J (e M))

theorem third {m : ℝ} (hm : 0 < m)
    (hp : (J (u M) - J (R M)) * (J (u M) - J (P M)) ≤
      m * (J (u M) - J (c M)) * (J (u M) - J (e M))) : test q m := by
  have tz := zt q
  have ts := (sz M).trans tz
  have tu := (us M).trans ts
  have tc := (cu M).trans tu
  have tr := (rc M).trans tc
  have hr : 0 < J (r M) :=
    div_pos (M.wp 1 (by decide) (by decide)) (pos q tr)
  apply cut hr (strict q (rc M) tc) (strict q (cu M) tu) (strict q (us M) ts)
    (strict q (sz M) tz) (strict q (zl M) ((lh M).trans (ht q))) (strict q (lh M) (ht q))
    (strict q (eu M) tu) hm (transported q) hp
  have ho := pos q ((ηe M).trans ((eu M).trans tu))
  have hi := pos q (it q)
  rw [threshold]
  field_simp
  linarith only [row_u q]

theorem third_overlap (hh : J (c M) + J (e M) ≤ J (P M) + J (R M)) : test q 1 := by
  have tu := (uz M).trans (zt q)
  have tP := (Pu M).trans tu
  exact third q one_pos (overlap (strict q (cP M) tP)
    (strict q (eP M) tP) (strict q (Pu M) tu) hh)

/-- Sum of both remaining gaps, before the quadratic correction. -/
def gaps := 2 * J (P M) - J (c M) - J (e M)

def span := J (P M) - J (R M)

theorem third_separate {d : ℝ} (hd : 0 ≤ d) (hh : gaps q + d < span q)
    (hw : d ^ 2 * span q ≤
      4 * (J (P M) - J (c M)) * (J (P M) - J (e M)) * (span q - (gaps q + d))) :
    test q (span q / (gaps q + d)) := by
  have tP := (Pz M).trans (zt q)
  have hc := strict q (cP M) tP
  have he := strict q (eP M) tP
  have ht : 0 < gaps q + d := by unfold gaps; linarith
  exact third q (div_pos (ht.trans hh) ht) (separate hc he hd hh hw)

theorem third_unconditional : test q (max 1 (span q / gaps q)) := by
  have tP := (Pz M).trans (zt q)
  have hc := sub_pos.mpr (strict q (cP M) tP)
  have he := sub_pos.mpr (strict q (eP M) tP)
  have hg : 0 < gaps q := by unfold gaps; linarith
  rcases le_or_gt (span q) (gaps q) with h | h
  · rw [max_eq_left ((div_le_one hg).mpr h)]
    apply third_overlap
    unfold gaps span at h
    linarith only [h]
  rw [max_eq_right ((one_lt_div hg).mpr h).le]
  have hh := third_separate q le_rfl (show gaps q + 0 < span q by simpa) (by
    have hp := sub_pos.mpr h
    rw [add_zero,zero_pow (by decide),zero_mul]
    positivity)
  rwa [add_zero] at hh

end SPR.N9.PeakChart
end
