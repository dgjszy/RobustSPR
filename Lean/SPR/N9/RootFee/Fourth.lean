import SPR.N9.RootFee.Base

/-!
# The fourth payment on the physical interval

Below one, the low quotient forces a strict decrease of the high
product from the fourth to the fifth position. Above one the requested
charge is automatic. This handles equality without a change of chart.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem lower (hg : G M (z M) < 1) : G M (v M) < G M (z M) := by
  have hs : min 1 (G M (v M)) < G M (z M) :=
    PeakChart.low_push (rc M) (RiseData.cs M) (cv M) (ev M) (middle M).2.2
  exact (min_lt_iff.mp hs).resolve_left hg.not_gt

theorem narrow (hg : G M (z M) < 1) :
    (K M - z M) * (h M - l M) < (l M - z M) * (h M - s M) := by
  have ht : highResidue M < (l M - v M) * (l M - f M) := by
    by_contra! hr
    have hs := rising M hr
    exact ((lower M hg).trans hg).not_ge (hs.1.trans hs.2).le
  have hs := mul_lt_mul (sub_lt_sub_left (sv M) (l M))
    (sub_le_sub_left ((ig M).trans (gf M)).le (l M)) (sub_pos.mpr (fl M))
    (sub_pos.mpr ((sv M).trans ((vf M).trans (fl M)))).le
  unfold highResidue at ht
  linarith only [ht,hs]

def high (t : ℝ) :=
  PeakChart.high (l M) (K M) (h M) (z M - P M - R M) t

theorem at_v : price M * high M (v M) < G M (v M) := by
  have hv := sub_pos.mpr ((middle M).2.2.trans ((zl M).trans (lh M)))
  have hc := sub_pos.mpr (cv M)
  have he := sub_pos.mpr (ev M)
  change price M * (PeakChart.due M (v M) * (l M - v M) / (h M - v M)) < _
  rw [G,price]
  field_simp
  linarith only [PeakChart.fourth_row M]

theorem pay (hh : slow M) (hg : G M (z M) < 1) :
    (l M - z M) * (K M - P M - R M) <
    G M (z M) / price M * (h M - z M) * (K M - z M) := by
  have hp := unit M hh
  have hp' := zero_lt_one.trans hp
  have hv := (at_v M).trans (lower M hg)
  have hz : min 1 (high M (z M)) < high M (v M) :=
    PeakChart.high_push (gap M) (middle M).2.2 (zl M) (lk M) (lh M)
  have h₁ := (mul_lt_mul_of_pos_left hz hp').trans hv
  have h₂ : price M * high M (z M) < G M (z M) := by
    rw [mul_min_of_nonneg _ _ hp'.le,mul_one] at h₁
    exact (min_lt_iff.mp h₁).resolve_left (hg.trans hp).not_gt
  have hk := sub_pos.mpr (E M).ik
  have hu := sub_pos.mpr ((zl M).trans (lh M))
  rw [high,PeakChart.high] at h₂
  field_simp at h₂ ⊢
  linarith only [h₂]

theorem full (hh : slow M) : K M - P M - R M < G M (z M) * (K M - e M) := by
  have hp := unit M hh
  have hv := zero_lt_one.trans hp
  have hj : 0 < K M - z M := sub_pos.mpr (E M).ik
  have hn : K M - z M < K M - P M - R M := by linarith only [gap M]
  rcases lt_or_ge (G M (z M)) 1 with hg | hg
  · have hs : 0 < G M (z M) / price M := div_pos (G_pos M (middle M).2.2.le) hv
    have hc := div_mul_cancel₀ (G M (z M)) hv.ne'
    have ht := hc.trans_lt hg
    have hu := sub_pos.mpr (zl M)
    have hm : h M - z M + (z M - e M) ≤ price M * (l M - z M + (z M - e M)) := by
      unfold slow at hh
      linarith only [hh]
    have hq : (h M - z M - (l M - z M)) * (K M - z M) <
        (l M - z M) * (h M - z M + (z M - e M) - (s M - e M)) := by
      linarith only [narrow M hg]
    have ht' := PeakGap.first hp hs ht (sub_pos.mpr ((eP M).trans (Ps M))) hj hn
      (PeakGap.cancel hp hs ht hu hj hn hm hq (pay M hh hg))
    rwa [hc,show z M - e M + (K M - z M) = K M - e M by ring] at ht'
  · have he := sub_pos.mpr ((ze M).trans (E M).ik)
    linarith only [mul_le_mul_of_nonneg_right hg he.le,eP M,R_pos M]

theorem fourth (hh : slow M) :
    (K M - P M - R M) * ((z M - c M) * (z M - e M)) ≤
      (z M - r M) * (z M - s M) * (K M - e M) := by
  have ht := full M hh
  rw [G,div_mul_eq_mul_div,lt_div_iff₀ (mul_pos (sub_pos.mpr (RiseData.cz M))
    (sub_pos.mpr (ze M)))] at ht
  exact ht.le

end SPR.N9.RootFee
end
