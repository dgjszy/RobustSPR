import SPR.N9.LowJet.Transfer
import SPR.N9.LowJet.Table

/-!
# Cover the two physical windows without an open-boundary assumption
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


variable {r : ℕ} {L p x y : ℝ} {u : Bool}

theorem wide (hr : r = 0 ∨ r = 1) (hy : Unit y) (hx : Unit x)
    (hp : 0 ≤ p) (hp' : p ≤ 3 / 2) (hl : Unit L) (hl' : 3 / 8 ≤ L) :
    0 ≤ value (pt y L p x 0 0) (blend u r) := by
  obtain ⟨w,hw,ew⟩ := segment hl' hl.2
  have hv : Unit (2 * p / 3) := ⟨by positivity,by linarith⟩
  have he := closed4 (table (u := u) (v := true) hr) hy hw hv hx
  rw [cell,if_pos rfl] at he
  have hh : 0 ≤ value (pt y w p x 0 0)
      (subAt 1 (N 3 + N 5 * .var 1) (N 8) (blend u r)) := by
    refine pull he ?_ ?_ ?_
    · norm_num [N,value]
    · change (3:ℕ) * (2 * p / 3) = p * (2:ℕ)
      push_cast
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  refine pull hh ?_ ?_ ?_
  · norm_num [N,value]
  · change (3:ℕ) + (5:ℕ) * w = L * (8:ℕ)
    push_cast
    linarith only [ew]
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem narrow (hr : r = 0 ∨ r = 1) (hy : Unit y) (hx : Unit x)
    (hp : x / 8 ≤ p) (hp' : p ≤ 3 / 2) (hl : Unit L) :
    0 ≤ value (pt y L p x 0 0) (blend u r) := by
  obtain ⟨w,hw,ew⟩ := segment hp hp'
  have he := closed4 (table (u := u) (v := false) hr) hy hl hw hx
  rw [cell,if_neg (by decide : ¬false = true)] at he
  refine pull he ?_ ?_ ?_
  · norm_num [N,value]
  · change x + ((12:ℕ) - x) * w = p * (8:ℕ)
    push_cast
    linarith only [ew]
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem cover (hr : r = 0 ∨ r = 1) (hy : Unit y) (hx : Unit x)
    (hp : 0 ≤ p) (hp' : p ≤ 3 / 2) (hl : Unit L) (hq : x / 2 ≤ p + L * x) :
    0 ≤ value (pt y L p x 0 0) (blend u r) := by
  rcases le_total (3/8) L with h|h
  · exact wide hr hy hx hp hp' hl h
  exact narrow hr hy hx (by linarith only [hq,mul_le_mul_of_nonneg_right h hx.1]) hp' hl
end
end SPR.N9.LowJet
