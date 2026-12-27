import SPR.N9.Fold.Chart

/-!
# The eight polynomial combinations read on the actual physical parameters
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

theorem vx : LowJet.Unit P.x := ⟨P.xp.le,P.x1.le⟩
theorem va : LowJet.Unit P.fa := ⟨P.fap.le,P.fa1.le⟩

namespace Up
variable {P} (u : P.Up)
include u

theorem ft_low : 3 / 7 < P.ft := by
  rw [ft,lt_div_iff₀ P.bp]
  linarith only [P.bh,u.height]

theorem actual (r l : Bool) :
    ∃ m n, 0 < m ∧ 0 ≤ n ∧
      0 ≤ Fold.total r l P.x P.fa P.b P.Y P.foldRoot P.boundH P.smallB m n := by
  by_cases h : 1 / 2 ≤ P.b
  · have ht : P.ft ≤ 1 := (div_le_one P.bp).mpr (by linarith only [h])
    let z := (7 * P.ft - 3) / 4
    have hz : LowJet.Unit z :=
      ⟨by unfold z; linarith only [u.ft_low],by unfold z; linarith only [ht]⟩
    have hy : 1 - P.fa * P.ft ^ 2 * P.fu = P.Y := by
      rw [fu,mul_div_cancel₀ _ (mul_pos P.fap (pow_pos P.ftp 2)).ne']
      ring
    have hw : Box P.x P.fa z P.fu := ⟨P.vx,P.va,hz,u.fu_unit⟩
    have hr : P.foldRoot = approx P.Y := if_pos (decide_eq_true h)
    rw [hr,smallB,boundH,min_eq_left h,max_eq_right h]
    exact high hw P.ft_eq (by unfold z; ring) P.ftp hy P.Yp r l
  have hw : Box P.x P.fl (2 * P.b) P.s :=
    ⟨P.vx,u.fl_unit,⟨mul_nonneg (by norm_num) P.bp.le,by linarith only [h]⟩,
      P.sp.le,u.g.s1.le⟩
  have hh : 1 - 2 * P.b * P.s ^ 2 * (1 - P.fl) = P.fa := by
    rw [P.ss,fl,sub_sub_cancel,mul_div_cancel₀ _ (mul_pos (mul_pos
      (by norm_num : (0:ℝ) < 2) P.bp) P.Yp).ne',fD,sub_sub_cancel]
  have hr : P.foldRoot = P.s := if_neg (by simpa [highB] using h)
  rw [hr,smallB,boundH,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
  simpa only [P.ss] using Fold.low hw hh r l
end Up
end
end SPR.N9.Plane.Data
