import SPR.N8.Twin.Factor

/-!
# Secants of the product divided by its argument

A descending late chord together with two early centres makes the
intercept large. The divided differences on the earlier interval then
cannot be positive.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

variable {A B : Pair} {a b x y : ℝ}

def product (A B : Pair) (t : ℝ) := A.val t * B.val t / t
def sec (A B : Pair) (a b : ℝ) :=
  a ^ 2 + a * b + b ^ 2 - 2 * (A.m + B.m) * (a + b) + 4 * A.m * B.m + A.p + B.p - A.p *
      B.p / (a * b)

theorem difference (A B : Pair) (ha : 0 < a) (hb : 0 < b) :
    product A B b - product A B a = (b - a) * sec A B a b := by
  unfold product sec Pair.val quad
  field_simp
  ring

theorem Pair.chord (A : Pair) (x y : ℝ) :
    A.val y * x - A.val x * y = (y - x) * (x * y - A.p) := by unfold val quad; ring

theorem Pair.delta (A : Pair) (x y : ℝ) :
    A.val y - A.val x = (y - x) * (x + y - 2 * A.m) := by unfold val quad; ring

theorem Pair.small (A : Pair) (hx : 0 < x) (hxy : x < y)
    (hm : A.m ≤ x) (h : product A B y < product A B x) : x * y < B.p := by
  have h₁ := A.nn hx.le
  have h₂ := B.nn (hx.trans hxy).le
  have h₃ : A.val x ≤ A.val y := by
    rw [← sub_nonneg,A.delta]
    exact mul_nonneg (sub_nonneg.mpr hxy.le) (by linarith only [hm,hxy])
  by_contra! he
  have h₄ : B.val x*y ≤ B.val y*x := by
    rw [← sub_nonneg,B.chord]
    exact mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr he)
  rw [product,product,div_lt_div_iff₀ (hx.trans hxy) hx,mul_assoc,mul_assoc] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left h₄ h₁ |>.trans
    (mul_le_mul_of_nonneg_right h₃ (mul_nonneg h₂ hx.le)))

theorem step (h₁ : 0 < a) (h₂ : 0 < b) (hab : a ≤ x)
    (hb : b ≤ x) (hx : x ≤ y) (hm : 2 * (A.m + B.m) ≤ x + y + a + b)
    (hp : (x * y) ^ 2 ≤ A.p * B.p) :
    sec A B a b ≤ sec A B x y := by
  have h₃ := h₁.trans_le hab
  have h₄ := h₃.trans_le hx
  have h₅ := mul_le_mul hab (hb.trans hx) h₂.le h₃.le
  have hr : x*y-a*b ≤ A.p*B.p/(a*b)-A.p*B.p/(x*y) := by
    have he : a*b*(x*y) ≤ A.p*B.p := by
      rw [sq] at hp
      exact (mul_le_mul_of_nonneg_right h₅ (mul_pos h₃ h₄).le).trans hp
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₅)]
  unfold sec
  linarith only [hr,mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ x+y-(a+b) by linarith only [hab,hb,hx])]

theorem late_center (ha : 0 < a) (hab : a < b) (hb : b < x) (hxy : x < y)
    (he : product A B a < product A B b) (hl : product A B y < product A B x) :
    a < A.m ∨ a < B.m := by
  by_contra! hm
  have h₁ := ha.trans hab
  have h₂ := h₁.trans hb
  have h₃ := hab.trans hb
  have hr : product B A y < product B A x := by simpa [product,mul_comm] using hl
  have hp := Pair.small B h₂ hxy (hm.2.trans h₃.le) hr
  have hq := Pair.small A h₂ hxy (hm.1.trans h₃.le) hl
  have hm' : A.m+B.m ≤ 2*a := by linarith only [hm.1,hm.2]
  have h₄ : (x*y)^2 ≤ A.p*B.p := by
    rw [sq]
    exact mul_le_mul hp.le hq.le (mul_pos h₂ (h₂.trans hxy)).le A.pp.le
  have ht := step ha h₁ h₃.le hb.le hxy.le
    (by linarith only [hm',hab,hb,hxy]) h₄
  have hu := sub_pos.mpr he
  have hv := sub_neg.mpr hl
  rw [difference _ _ ha h₁] at hu
  rw [difference _ _ h₂ (h₂.trans hxy)] at hv
  exact (neg_of_mul_neg_right hv (sub_nonneg.mpr hxy.le)).not_ge
    ((pos_of_mul_pos_right hu (sub_nonneg.mpr hab.le)).le.trans ht)

end
end SPR.N8.Twin
