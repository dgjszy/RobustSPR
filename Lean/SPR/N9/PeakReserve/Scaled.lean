import SPR.N9.FifthGain.PeakBound
import SPR.N9.PeakReserve.Sum
import SPR.N9.RootFee.Forced

/-!
# A common square on both inequalities at the same extremizer

All roots in this file are normalized by the second lower even root.
The slope sum uses strict lower bounds for the two chord slopes.
-/

noncomputable section
namespace SPR.N9.PeakReserve
open Pencil Split Chord9 Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)
open PeakPrice (top left right)

variable (M : Face)

def a := r M + s M - c M
def b₀ := R M + P M - η M

theorem ap : 0 < a M := by
  unfold a
  linarith only [RootFee.rp M,RiseData.cs M]

theorem bp : 0 < b₀ M := by
  unfold b₀
  linarith only [R_pos M,ηe M,eP M]

theorem tp : 0 < top M :=
  div_pos ((RiseData.zp M).trans ((zl M).trans (lh M))) (RiseData.zp M)

theorem lt₁ : left M < top M := div_lt_div_of_pos_right (lh M) (RiseData.zp M)
theorem lt₂ : right M < top M := div_lt_div_of_pos_right (Secant.hw M) (RiseData.zp M)

theorem first : a M / z M < Chord9.first M := by
  unfold a
  rw [sub_div,add_div]
  exact RiseData.chord (Secant.low M).rc (Secant.low M).cs (Secant.pp M _)
    (Secant.Low.prod (Secant.pp M _) (Secant.small M _).le (Secant.low M).ci)

theorem second : b₀ M / z M < Chord9.second M := by
  unfold b₀
  rw [sub_div,add_div]
  exact RiseData.chord (Secant.low M).RH (Secant.low M).HP (Secant.pp M _)
    (Secant.Low.prod (Secant.pp M _) (Secant.small M _).le (Secant.low M).hi)

def both := Chord9.first M * Chord9.second M

theorem small : both M < top M * top M := by
  have hp := RiseData.zp M
  exact mul_lt_mul ((first_below M).trans
    (div_lt_div_of_pos_right ((sz M).trans ((zl M).trans (lh M))) hp))
    ((second_below M).trans (div_lt_div_of_pos_right
      ((Pz M).trans ((zl M).trans (lh M))) hp)).le (Chord9.right_good M).pos (tp M).le

theorem charge :
    (1 - inverseMax M) * (top M)^2 < cost (both M) (lost (M := M)) := by
  obtain ⟨q⟩ := Secant.exists_peak M
  have hv := mul_pos (sub_pos.mpr (lt₁ M)) (sub_pos.mpr (lt₂ M))
  exact gain q.xp q.gap (tp M) (Secant.domain M _)
    (mul_pos (Chord9.left_good M).pos (Chord9.right_good M).pos) (small M) hv
    (inv_pos M) (high_cut q)

theorem spread :
    top M * (top M + a M / z M + b₀ M / z M - left M - right M) <
      2 * cost (a M / z M * (b₀ M / z M)) (lost (M := M)) := by
  obtain ⟨q⟩ := Secant.exists_peak M
  have hm := (PeakPrice.joint_below q).1.trans (lt₁ M)
  have ha := div_pos (ap M) (RiseData.zp M)
  have hb := div_pos (bp M) (RiseData.zp M)
  exact sum q.xp q.gap (tp M) (Secant.domain M _) (lt₁ M) (lt₂ M) hm ha hb
    (low q.xp q.gap (Chord9.left_good M) (Chord9.right_good M)
      ha (first M) hb (second M)) (PeakPrice.joint_drop q)

end SPR.N9.PeakReserve
end
