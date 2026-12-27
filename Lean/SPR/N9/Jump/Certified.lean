import SPR.N9.Jump.Price

/-!
# The unbounded coordinate is the excess of p over three halves
-/
namespace SPR.N9.Jump
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

variable {a : Bool} {n : ℕ} {p b e l : ℝ}

theorem half_open (h : check a n = true)
    (hp : 0 ≤ p) (hb : LowJet.Unit b) (he : LowJet.Unit e) (hl : LowJet.Unit l) :
    0 ≤ value (pt p b e l 0 0) (stretch a n) := by
  have hu : On 1 (stretch a n) := by
    apply closer
    apply closer
    apply closer
    intro x hx _
    have hh := Radix.sound h x hx
    have hs : 0 < value x (N 1 + .var 3) := by
      simpa [value,N] using add_pos_of_pos_of_nonneg one_pos (hx 3)
    exact nonneg_of_mul_nonneg_left hh (pow_pos hs 5)
  apply hu
  · intro j
    match j with
    | 0 => exact hp
    | 1 => exact hb.1
    | 2 => exact he.1
    | 3 => exact hl.1
    | 4 | 5 | _ + 6 => exact le_rfl
  intro j hj
  match j with
  | 0 => omega
  | 1 => exact hb.2
  | 2 => exact he.2
  | 3 => exact hl.2
  | 4 | 5 | _ + 6 => exact zero_le_one

theorem certified (h : check a n = true)
    (hp : 3 / 2 ≤ p) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (he : 0 ≤ e) (he' : b + e ≤ 1) (hl : LowJet.Unit l) :
    0 ≤ formula a p b e l (n * b / 2) := by
  have hi : 0 < 1 - b := by linarith only [hb']
  have hk : LowJet.Unit (e / (1 - b)) :=
    ⟨div_nonneg he hi.le,(div_le_one hi).mpr (by linarith only [he'])⟩
  have hm : LowJet.Unit (2 * b) := ⟨by positivity,by linarith only [hb']⟩
  have ht := half_open h (sub_nonneg.mpr hp) hm hk hl
  unfold stretch at ht
  have hu : 0 ≤ value (pt p (2 * b) (e / (1 - b)) l 0 0)
      (subAt 1 (.var 1) (N 2) (span a n)) := by
    refine pull ht ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,pt]; ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  have hv : 0 ≤ value (pt p b (e / (1 - b)) l 0 0) (span a n) := by
    refine pull hu ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,pt]; ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  unfold span at hv
  have hw : 0 ≤ value (pt p b e l 0 0) (start a n) := by
    refine pull hv ?_ ?_ ?_
    · norm_num [value,N]
    · simp only [value,N,pt,Nat.cast_one,mul_one]
      exact mul_div_cancel₀ _ hi.ne'
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  unfold start at hw
  suffices 0 ≤ value (pt p b e l (n * b / 2) 0)
      (formula a (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) by
    cases a <;> exact this
  refine pull (x := pt p b e l (n * b / 2) 0) hw ?_ ?_ ?_
  · norm_num [value,N]
  · norm_num [value,N,pt]
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
end
end SPR.N9.Jump
