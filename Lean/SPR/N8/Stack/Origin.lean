import SPR.N8.Twin.Chords
import SPR.N8.Twin.Rates
import SPR.N8.Central.Separation

/-!
# Moving the left base point of a monic quadratic

A single real quadratic identity handles complex pairs, repeated roots and
two negative real roots without a root selection.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Twin Middle

def shift (A : Pair) (r : ℝ) (hr : 0 ≤ r) (hp : 0 < A.val r) : Pair :=
  ⟨A.m - r,A.val r,hp,by
    intro t ht
    have he := A.nn (add_nonneg hr ht)
    unfold Pair.val quad at he ⊢
    linarith only [he]⟩

def slope₂ (A B : Pair) (r x y : ℝ) :=
  x ^ 2 + x * y + y ^ 2 - 2 * (A.m + B.m) * (x + y - r) + 4 * A.m * B.m + A.p + B.p+
    r * (x + y + r - 4 * (A.m + B.m)) - A.val r * B.val r / ((x - r) * (y - r))

def quotient (A B : Pair) (r t : ℝ) := A.val t*B.val t/(t-r)

theorem secant (A B : Pair) {r x y : ℝ} (hx : r < x) (hy : r < y) :
    quotient A B r y - quotient A B r x=(y - x) * slope₂ A B r x y := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hy
  unfold quotient slope₂
  field_simp
  unfold Pair.val quad
  ring

def lose (A B : Pair) (r t : ℝ) := 1/(t-r)-A.rate t-B.rate t

theorem diagonal (A B : Pair) {r x : ℝ} (hx : r < x)
    (ha : 0 < A.val x) (hb : 0 < B.val x) :
    lose A B r x = -slope₂ A B r x x / quotient A B r x := by
  have h₁ := sub_pos.mpr hx
  unfold quotient slope₂ lose Pair.rate
  field_simp
  unfold Pair.val quad
  ring

theorem change (A : Pair) {r x y : ℝ} :
    A.val y * (x - r) - A.val x * (y - r) = (y - x) * ((x - r) * (y - r) - A.val r) := by
  unfold Pair.val quad
  ring

theorem mass {A B : Pair} {r x y : ℝ} (hr : 0 ≤ r) (hx : r < x) (h : x < y)
    (hm : B.m ≤ x) (hd : quotient A B r y < quotient A B r x) :
    (x - r) * (y - r) < A.val r := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr (hx.trans h)
  have h₃ := sub_pos.mpr h
  have h₄ : B.val x ≤ B.val y := by
    rw [← sub_nonneg,B.delta]
    exact mul_nonneg h₃.le (by linarith only [hm,h])
  by_contra! he
  have h₅ : A.val x*(y-r) ≤ A.val y*(x-r) := by
    rw [← sub_nonneg,change]
    exact mul_nonneg h₃.le (sub_nonneg.mpr he)
  rw [quotient,quotient,div_lt_div_iff₀ h₂ h₁,mul_right_comm,mul_right_comm _ (B.val x)] at hd
  exact hd.not_ge (mul_le_mul h₅ h₄ (B.nn (hr.trans hx.le))
    (mul_nonneg (A.nn (hr.trans (hx.trans h).le)) h₁.le))

end
end SPR.N8.Stack
