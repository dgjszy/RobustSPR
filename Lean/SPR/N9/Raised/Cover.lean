import SPR.N9.Raised.Positive

/-!
# Reconstitute the original b from its two exact normalizations
-/
namespace SPR.N9.Raised
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

theorem verified {h r : Bool} {i : ℕ} (hi : i ≤ 3) : check h r i = true := by
  cases h <;> cases r <;> interval_cases i
  · exact row000
  · exact row001
  · exact row002
  · exact row003
  · exact row000
  · exact row001
  · exact row012
  · exact row013
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row100
  · exact row101
  · exact row112
  · exact row113

def raw (h r : Bool) (i : ℕ) :=
  diff h r i (.var 0 : Expr) (.var 0 + .var 1) (.var 2) (.var 3)

theorem read (h r : Bool) (i : ℕ) (p x b u : ℝ) :
    value (pt p x b u 0 0) (raw h r i) = diff h r i p (p + x) b u := by
  cases h <;> cases r <;>
    match i with
    | 0 | 1 | 2 | _ + 3 => rfl

structure Window (h : Bool) (p q b u : ℝ) : Prop where
  pp : 0 < p
  pq : p < q
  bp : 0 < b
  b1 : b < 1
  low : h = false → 1 ≤ 2 * (1 + q) * b ∧ b ≤ 1 / 2
  high : h = true → 1 / 2 ≤ b
  up : 0 < u
  u1 : u < 1

namespace Window
variable {h : Bool} {p q b u : ℝ} (w : Window h p q b u)
include w

theorem val (r : Bool) {i : ℕ} (hi : i ≤ 3) {y : ℝ} (hy : LowJet.Unit y) :
    0 ≤ value (pt p (q - p) y u 0 0) (cell h r i) := by
  have he : On 2 (cell h r i) := closer (closer
    (fun x hx _ => Radix.sound (verified hi) x hx))
  apply he
  · intro j
    match j with
    | 0 => exact w.pp.le
    | 1 => exact (sub_pos.mpr w.pq).le
    | 2 => exact hy.1
    | 3 => exact w.up.le
    | 4 | 5 | _ + 6 => exact le_rfl
  intro j hj
  match j with
  | 0 | 1 => omega
  | 2 => exact hy.2
  | 3 => exact w.u1.le
  | 4 | 5 | _ + 6 => exact zero_le_one

theorem sign (r : Bool) {i : ℕ} (hi : i ≤ 3) : 0 ≤ diff h r i p q b u := by
  suffices 0 ≤ value (pt p (q - p) b u 0 0) (raw h r i) by rwa [read,add_sub_cancel] at this
  cases h
  · obtain ⟨hl,hb⟩ := w.low rfl
    have hq := w.pp.trans w.pq
    have hy : LowJet.Unit ((2 * (1 + q) * b - 1) / q) :=
      ⟨div_nonneg (sub_nonneg.mpr hl) hq.le, (div_le_one hq).mpr
        (by linarith only [mul_le_mul_of_nonneg_left hb (add_pos one_pos hq).le])⟩
    have ht := w.val r hi hy
    simp only [cell,Bool.false_eq_true,↓reduceIte] at ht
    refine pull ht ?_ ?_ ?_
    · norm_num [value,pt,N]
      positivity
    · norm_num [value,pt,N]
      field_simp
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  have hy : LowJet.Unit (2 * b - 1) :=
    ⟨by linarith only [w.high rfl],by linarith only [w.b1]⟩
  have ht := w.val r hi hy
  simp only [cell,↓reduceIte] at ht
  refine pull ht ?_ ?_ ?_
  · norm_num [value,pt,N]
  · norm_num [value,pt,N]; ring
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
end Window
end
end SPR.N9.Raised
