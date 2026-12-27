import SPR.N9.Fold.Return

/-!
# Eliminate the raised toll for all four words and their physical orientations
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Fold
variable (P : Data)

theorem fold_eq (r l : Bool) (m n : ℝ) :
    Fold.total r l P.x P.fa P.b P.Y P.foldRoot P.boundH P.smallB m n =
    m * P.foldFee (if r then P.b else 0) +
      n * (if r then 1 else P.fa * P.fy) * P.Y ^ 3 *
        P.foldAngle (if l then P.fa + P.b * P.Y else P.boundH) (if l then P.fd else 1) := by
  norm_num only [Fold.total,Cross.Cone.N,Nat.cast_one,Nat.cast_zero,P.fG_eq]
  rfl

namespace Up
variable {P} (u : P.Up)
include u

theorem no_pair (r l : Bool) (hr : P.foldFee (if r then P.b else 0) < 0)
    (hl : P.foldAngle (if l then P.fa + P.b * P.Y else P.boundH) (if l then P.fd else 1) < 0) :
    False := by
  obtain ⟨m,n,hm,hn,he⟩ := u.actual r l
  rw [P.fold_eq] at he
  have hc : 0 < (if r then 1 else P.fa * P.fy) := by
    split
    · exact one_pos
    exact mul_pos P.fap P.fyp
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hm hr)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hn hc.le)
      (pow_pos P.Yp 3).le) hl.le)).not_ge he

theorem impossible : False := by
  have ht (r : Bool) (h : P.foldFee (if r then P.b else 0) < 0) : False := by
    rcases u.angles with ha|ha
    · exact u.no_pair r false h ha
    exact u.no_pair r true h ha
  rcases u.prices with hh|hh
  · exact ht false (u.fee_neg hh)
  exact ht true (u.fee_neg hh)
end Up

/-- Equation (1677). The remaining chart includes equality at M(q) = 1. -/
theorem Ridge.toll_le {P : Data} (g : P.Ridge) : P.M P.q ≤ 1 :=
  le_of_not_gt fun h => Up.impossible ⟨g,h⟩

theorem Tests.toll_le {P : Data} (g : P.Tests) : P.M P.q ≤ 1 := g.ridge.toll_le

end
end SPR.N9.Plane.Data
