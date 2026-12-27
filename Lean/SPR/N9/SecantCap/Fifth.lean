import SPR.N9.SecantCap.Top

/-!
# Returning to the same two free contacts

The saving has a positive part. Its lower bound on the lost high
product is needed only if the positive part is active.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def saving :=
  ResiduePair.saving (s M) (z M) (l M) (highResidue M)

theorem one : saving M ≤ 1 := by
  unfold saving ResiduePair.saving
  exact max_le zero_le_one (sub_le_self _ (div_pos (high_pos M)
    (mul_pos (distance M) (sub_pos.mpr (zl M)))).le)

theorem charge (hs : small M) :
    EarlyCharge.price M * (quota M * rate (far M)) * far M ≤ near M * saving M := by
  have ht : quota M * rate (far M) < RootFee.price M :=
    (price M hs).trans_le (mul_le_of_le_one_right
      (mul_pos (inv_pos M) (by norm_num : (0 : ℝ) < 17 / 12)).le
      (sub_le_self _ (EarlyCharge.up M).le))
  have hk := sub_pos.mpr (E M).ik
  have hv : quota M * rate (far M) * (K M - z M) < ResiduePair.S M := by
    exact mul_lt_mul ht (by linarith only [RootFee.gap M]) hk
      (mul_pos (inv_pos M) (by norm_num : (0 : ℝ) < 17 / 12)).le
  have h₁ := mul_le_mul_of_nonneg_left hv.le (EarlyCharge.price_nonneg M)
  have he : EarlyCharge.price M * ResiduePair.S M = (l M - s M) * saving M :=
    div_mul_cancel₀ _ (ResiduePair.charged M).ne'
  rw [he] at h₁
  unfold far at h₁
  have hn : 0 ≤ saving M := le_max_left _ _
  rw [far,near,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [h₁,mul_nonneg (sub_pos.mpr ((eP M).trans (Ps M))).le hn]) (sp M).le

theorem product (hs : 0 < saving M) :
    (1 - near M) * (far M - near M) ≤ near M ^ 2 * (1 - saving M) := by
  have hp := distance M
  have hl := sub_pos.mpr (zl M)
  have he := sub_pos.mpr (RootFee.le' M)
  have hh := sp M
  have hd := mul_pos hp hl
  have hv : 1 - saving M = highResidue M / ((l M - s M) * (l M - z M)) := by
    unfold saving ResiduePair.saving at hs ⊢
    rw [max_eq_right ((lt_max_iff.mp hs).resolve_left (lt_irrefl _)).le]
    ring
  have hu : (l M - s M) * (l M - z M) ≤ (l M - e M)^2 := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left ((eP M).trans (Ps M)).le _)
      (sub_le_sub_left (RootFee.ze M).le _) hl.le he.le
  have ht : highResidue M ≤ (l M - e M)^2 * (1 - saving M) := by
    rw [hv,← mul_div_assoc,le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hu (high_pos M).le).trans_eq (mul_comm _ _)
  have hf : 1 - near M = (h M - l M) / span M := by
    rw [near,one_sub_div hh.ne']
    unfold span
    ring
  rw [hf,far,near,← sub_div,div_mul_div_comm,div_pow,div_mul_eq_mul_div,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_left (by linarith only [RootFee.ze M])
    (sub_pos.mpr (lh M)).le

theorem split :
    target M * (1 - share M) < (1 - target M) * (EarlyCharge.price M +
      share M * ((l M - e M) / (l M - r M))) := by
  have ht := EarlyCharge.reading (rc M) (RiseData.cs M) (sz M) (zl M)
    (ResiduePair.charged M) (H := saving M) (ResiduePair.bound M)
  change (s M - e M) / (z M - s M) < EarlyCharge.price M +
    ((c M - r M) * EarlyCharge.price M + (c M - r M) / (l M - r M) * (l M - e M)) /
      (z M - c M) at ht
  have ha := sub_pos.mpr (sz M)
  have hb := sub_pos.mpr ((RiseData.cs M).trans (sz M))
  have hc := sub_pos.mpr (RootFee.rz M)
  have hd := sub_pos.mpr ((RootFee.rz M).trans (zl M))
  have he := sub_pos.mpr (RootFee.ze M)
  rw [target,share]
  field_simp at ht ⊢
  linarith only [ht]

end SPR.N9.SecantCap
end
