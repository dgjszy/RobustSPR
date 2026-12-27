import SPR.N9.Spur.Ratio

/-!
# Four strict factors in the large-radius case
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem middle {z : ℝ} (ht : B.τ < z) (hu : z < B.u) :
    1 < mid (B := B) z := by
  unfold mid
  rw [one_lt_div (mul_pos (sub_pos.mpr B.τv) (sub_pos.mpr hu))]
  linarith only [mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr ht)]

theorem frontOne : 1 < R.front := by
  unfold front
  rw [one_lt_div (mul_pos (sub_pos.mpr R.fu) B.vpos)]
  linarith only [mul_pos (sub_pos.mpr B.uv) R.pf]

include R in
theorem ellOne (hq : B.y * I.Ω ≤ B.L.p) : 1 < ell (B := B) := by
  have hl := mul_lt_mul_of_pos_right (B.uv.trans B.vy) B.vpos
  have hr := mul_lt_mul_of_pos_left I.vo B.ypos
  have hp : B.u * B.v < B.L.p := by linarith
  unfold ell
  rw [one_lt_div (mul_pos R.Lpos B.upos)]
  unfold Twin.Pair.val Twin.quad
  linarith only [mul_pos (sub_pos.mpr B.uv) (sub_pos.mpr hp)]

private theorem factors {a b c d w : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hd : 1 < d) (h : a * b * c * d ≤ w) : a < w ∧ b < w ∧ c < w := by
  have hab := one_lt_mul_of_lt_of_le ha hb.le
  have habc := one_lt_mul_of_lt_of_le hab hc.le
  have hw := (lt_mul_of_one_lt_right (zero_lt_one.trans habc) hd).trans_le h
  have hw' := (lt_mul_of_one_lt_right (zero_lt_one.trans hab) hc).trans hw
  exact ⟨(lt_mul_of_one_lt_right (zero_lt_one.trans ha) hb).trans hw',
    (lt_mul_of_one_lt_left (zero_lt_one.trans hb) ha).trans hw',
    (lt_mul_of_one_lt_left (zero_lt_one.trans hc) hab).trans hw⟩

theorem bounds (hq : B.y * I.Ω ≤ B.L.p) :
    ell (B := B) < (R.Y + (B.v - B.u)) / R.Y ∧
    mid (B := B) I.β < (R.Y + (B.v - B.u)) / R.Y ∧
    R.front < (R.Y + (B.v - B.u)) / R.Y :=
  factors (R.ellOne hq) (middle I.tb I.bu) R.frontOne (middle R.tg R.gu) R.ratio

end Coordinates


end
end SPR.N9.Spur

