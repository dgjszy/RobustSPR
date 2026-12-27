import SPR.N9.FourValues.Pin
import SPR.N9.SixValues.Rows

/-!
# True-endpoint determinant on the four one-ended words

Only the actual endpoint ratio F/H appears in the test. In particular
the three late weak roots of the two-pole normalization do not occur.
-/
namespace SPR.N9.FourValues
noncomputable section
open Shift Polynomial SixValues Bands Ratio

variable {D : Data} (R : Rows D)

def front : Fin 4 → Point :=
  ![truePoint R.first,truePoint R.second,truePoint R.third,truePoint R.fourth]

def mid : Point := Sum.elim (fun a => truePoint a) (fun a => truePoint a) R.middle
def back : Fin 4 → Point :=
  ![truePoint R.fifth,truePoint R.sixth,mid R,truePoint R.last]

theorem front_live (i : Fin 4) : live D (front R i) := by
  fin_cases i
  · exact live_pin R.ok R.first
  · exact live_pin R.ok R.second
  · exact live_pin R.ok R.third
  · exact live_pin R.ok R.fourth

theorem mid_live : live D (mid R) := by
  unfold mid
  cases R.middle with
  | inl a => exact live_pin R.ok a
  | inr a => exact live_pin R.ok a

theorem mid_time : (mid R).t = R.m.t := by
  unfold mid Rows.m
  cases R.middle <;> rfl

theorem mid_sign : Xval D (mid R).t < 0 := by
  unfold mid
  cases R.middle with
  | inl a => exact a.sign true
  | inr a => exact a.sign true

theorem back_live (i : Fin 4) : live D (back R i) := by
  fin_cases i
  · exact live_pin R.ok R.fifth
  · exact live_pin R.ok R.sixth
  · exact mid_live R
  · exact live_pin R.ok R.last

theorem increasing_front : StrictMono (fun i => (front R i).t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact R.τa
  · exact R.ab
  · exact R.bw

theorem increasing_back : StrictMono (fun i => (back R i).t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact R.vx
  · exact R.xm.trans_eq (mid_time R).symm
  · exact (mid_time R).trans_lt R.mq

theorem separated (i j : Fin 4) : (front R i).t < (back R j).t := by
  have hi : (front R i).t ≤ (front R 3).t :=
    (increasing_front R).monotone (by omega : i ≤ 3)
  have hj : (back R 0).t ≤ (back R j).t :=
    (increasing_back R).monotone (Fin.zero_le j)
  exact hi.trans_lt (R.wv.trans_le hj)

theorem last_scale : 0 < scale D (back R) := by
  rw [scale,Fin.prod_univ_four]
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (R.fifth.sign true) (R.sixth.sign true)) (mid_sign R))
    (R.last.sign true)

theorem first_scale : Signed (!(choice true R.cell)) (scale D (front R)) := by
  rw [scale,Fin.prod_univ_four]
  have e : 0 < Xval D R.first.t * Xval D R.second.t * Xval D R.third.t :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (R.first.sign true) (R.second.sign true))
      (R.third.sign true)
  exact (R.fourth.sign true).left e

/-- The sign of the true-endpoint determinant distinguishes the two families. -/
theorem direction : Signed (!(choice true R.cell)) (area (front R) (back R)) := by
  have hz := orientation R.ok R.pos (front_live R) (back_live R)
    (increasing_front R) (increasing_back R) (separated R)
  have hh := pos_of_mul_pos_left hz (last_scale R).le
  have hs := first_scale R
  cases h : !(choice true R.cell) <;> rw [h] at hs
  · exact neg_of_mul_pos_right hh (le_of_lt hs)
  · exact pos_of_mul_pos_right hh (le_of_lt hs)

end
end SPR.N9.FourValues
