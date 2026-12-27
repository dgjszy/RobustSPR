import SPR.N9.SecantCap.Third
import SPR.N9.PeakArc.Fifth

/-!
# The nonsingular upper estimate

Retain (f − s)/(f − c) and the true denominator at f before
using the high distance. No division by the gap z − P is needed.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem low_share (hs : small M) : 50 * c M < z M := by
  have ht := mul_pos (EarlyCharge.up M) (sub_pos.mpr (Pz M))
  unfold small at hs
  linarith only [hs,ht,EarlyCharge.position M,mul_pos (EarlyCharge.up M) (R_pos M)]

theorem tiny (hs : small M) : 50 * share M ≤ 1 := by
  rw [share,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr (RootFee.rz M))]
  linarith only [low_share M hs,RootFee.rp M]

theorem shift (hs : small M) :
    share M * ((l M - e M) / (l M - r M)) ≤ near M * (3 / 49) := by
  have hd := sub_pos.mpr ((RootFee.rz M).trans (zl M))
  have he := sub_pos.mpr (RootFee.le' M)
  have hu : 49 * span M ≤ 150 * (l M - r M) := by
    unfold span
    linarith only [twice M,low_share M hs,zl M,rc M,(R_pos M).trans (R_e M)]
  rw [near,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hd (sp M)]
  linarith only [mul_le_mul_of_nonneg_right (tiny M hs) (mul_pos he (sp M)).le,
    mul_le_mul_of_nonneg_right hu he.le]

theorem amount :
    PeakArc.amount M * (h M - l M) ≤ l M - e M := by
  have ht := sub_pos.mpr (lh M)
  have hp : h M - l M ≤ ψ M (f M) := by
    rw [ψ_eval M (fl M)]
    linarith only [lk M,fl M,div_pos (high_pos M) (sub_pos.mpr (fl M))]
  have hm : max 0 (-slopeψ M) ≤ 1 := by
    apply max_le zero_le_one
    unfold slopeψ
    linarith only [div_pos (high_pos M) (mul_pos (sub_pos.mpr ((vf M).trans (fl M)))
      (sub_pos.mpr (fl M)))]
  rw [PeakArc.amount,div_mul_eq_mul_div,div_le_iff₀ (ψ_pos M (fl M))]
  exact mul_le_mul ((mul_le_of_le_one_left (sub_pos.mpr ((ev M).trans (vf M))).le
    hm).trans (sub_le_sub_right (fl M).le _)) hp ht.le (sub_pos.mpr (RootFee.le' M)).le

theorem fraction :
    (f M - s M) / (f M - c M) < (l M - e M) / (l M - c M) := by
  have hd := sub_pos.mpr ((cv M).trans (vf M))
  rw [div_lt_div_iff₀ hd (sub_pos.mpr (((cv M).trans (vf M)).trans (fl M)))]
  linarith only [mul_pos (sub_pos.mpr (RiseData.cs M)) (sub_pos.mpr (fl M)),
    mul_pos hd (sub_pos.mpr ((eP M).trans (Ps M)))]

theorem upper (hs : small M) : target M < near M * (51 / 49) := by
  have hu : share M * ((f M - s M) / (f M - c M)) * (h M - l M) ≤
      (l M - e M) * (2 / 49) := by
    have ht := sub_pos.mpr (((cv M).trans (vf M)).trans (fl M))
    have hh := sub_pos.mpr (lh M)
    have he := sub_pos.mpr (RootFee.le' M)
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fraction M).le (wp M).le) hh.le)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ht]
    have hv : 49 * (h M - l M) ≤ 100 * (l M - c M) := by
      linarith only [low_share M hs,zl M,twice M]
    linarith only [mul_le_mul_of_nonneg_right (tiny M hs) (mul_pos he hh).le,
      mul_le_mul_of_nonneg_right hv he.le]
  rw [target,near,div_mul_eq_mul_div,div_lt_div_iff₀ (sub_pos.mpr (RootFee.ze M)) (sp M)]
  unfold span share at *
  linarith only [mul_lt_mul_of_pos_right (PeakArc.record M) (sub_pos.mpr (lh M)),
    mul_le_mul_of_nonneg_left hu (sub_pos.mpr (RootFee.ze M)).le,
    mul_le_mul_of_nonneg_left (amount M) (sub_pos.mpr (sz M)).le]

end SPR.N9.SecantCap
end
