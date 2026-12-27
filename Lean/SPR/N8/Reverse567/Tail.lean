import SPR.N8.Reverse567.Lower
import SPR.N8.Reverse567.Majorant

/-!
# Eliminate y, p and q from the necessary square inequality (239)

All displayed functions keep the original physical coordinates. The pivot
is subtracted only inside distances.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def massL (B : Frame) (w : ℝ) :=
  (B.Y - w) * B.leftPole w / (B.n - B.h) * (B.h / B.n)

def massR (B : Frame) (w : ℝ) :=
  (B.Y - w) * B.rightPole w / (B.l - B.n) * (B.l / B.n)

def I (B : Frame) (w : ℝ) :=
  B.massL w * (B.δ - B.n) * (B.l - B.n) / (B.δ - B.h)

def J (B : Frame) (w : ℝ) :=
  B.massR w * (B.δ - B.n) * (B.n - B.h) / (B.l - B.δ)

def threshold (B : Frame) (w : ℝ) :=
  max (B.floorY w) (B.lower w - (B.Y - w) * B.M w B.n)

/-- Terminal comparison with no mention of the three contact positions. -/
def SquareBound (B : Frame) (w : ℝ) :=
  Real.sqrt (B.J w) + Real.sqrt ((B.l - B.h) * B.threshold w) < Real.sqrt (B.I w)

variable {w : ℝ} (P : B.Pivot w)

include H P

theorem Data.leftValue :
    (B.Y - w) * B.fromLeft w B.n =
      B.massL w * (B.p - B.n) * (B.q - B.n) / ((B.p - B.h) * (B.q - B.h)) := by
  have h₁ := sub_pos.mpr H.strict_hn
  have h₂ := sub_pos.mpr B.hp'
  have h₃ := sub_pos.mpr (B.hp'.trans B.pq)
  have hn := B.np
  have hw := P.pw
  unfold fromLeft massL angle
  field_simp
  ring

omit H P in
theorem rightValue (B : Frame) (w : ℝ) :
    (B.Y - w) * B.fromRight w B.n =
      B.massR w * (B.p - B.n) * (B.q - B.n) / ((B.l - B.p) * (B.l - B.q)) := by
  have h₁ := sub_pos.mpr (B.ny.trans B.yl)
  have h₂ := sub_pos.mpr B.pl
  have h₃ := sub_pos.mpr B.ql
  have hn := B.np
  unfold fromRight massR angle
  field_simp
  ring

theorem Data.square : ∃ S : Square,
    S.I = B.I w ∧ S.J = B.J w ∧ S.L + S.g = B.l - B.h ∧ S.total = B.costN w := by
  have hh := sub_pos.mpr H.strict_hn
  have hl := sub_pos.mpr (B.ny.trans B.yl)
  have hy := sub_pos.mpr (P.wi.trans B.iY)
  let S : Square := ⟨B.massL w,B.massR w,B.n-B.h,B.l-B.n,B.p-B.n,B.δ-B.n,B.q-B.n,
    mul_pos (div_pos (mul_pos hy P.left) hh) (div_pos B.hp B.np),
    mul_pos (div_pos (mul_pos hy P.right) hl) (div_pos B.lp B.np),hh,
    sub_pos.mpr B.np',sub_lt_sub_right (B.pN.trans B.Nδ) _,
    sub_lt_sub_right B.δq _,sub_lt_sub_right B.ql _⟩
  refine ⟨S,?_,?_,?_,?_⟩
  · dsimp only [S,Square.I,I]
    rw [sub_add_sub_cancel]
  · dsimp only [S,Square.J,J]
    rw [sub_sub_sub_cancel_right]
  · exact sub_add_sub_cancel _ _ _
  · dsimp only [S,Square.total]
    rw [costN,B.splitValue w H.strict_hn (B.ny.trans B.yl),mul_sub (B.Y-w),H.leftValue P,
      rightValue B,sub_add_sub_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]

/-- A strict inequality involving only the remaining two masses. -/
theorem Data.terminalBound (hc : B.Curved) : B.SquareBound w := by
  obtain ⟨S,hi,hj,hg,he⟩ := H.square P
  have hm : B.threshold w < S.total := by
    rw [he]
    exact max_lt (H.lowerN P hc) (H.lowerPole P hc)
  have hh : 0 < B.threshold w := P.floorPos.trans_le (le_max_left _ _)
  have ht := S.root (hh.trans hm)
  rw [hi,hj,hg] at ht
  exact lt_trans (add_lt_add_right (Real.sqrt_lt_sqrt
    (mul_pos (sub_pos.mpr B.hl) hh).le (mul_lt_mul_of_pos_left hm (sub_pos.mpr B.hl))) _) ht

end Frame

end
end SPR.N8.Reverse567
