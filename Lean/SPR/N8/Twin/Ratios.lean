import SPR.N8.Twin.Select
import SPR.N8.Head.Exclusion

/-!
# Reading the two chord ratios of the four-degree remainder

Each selected factor is evaluated at the original argument. Absolute
values disappear only after applying positivity on the physical ray.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Head Chord

variable {a b u v x y g j n r : ℝ} {S J : ℝ[X]}

def Lower (S : ℝ[X]) (a b u v r g j : ℝ) :=
  let f := Chord.dist a b
  f r * f u * f v * f g * f j ≤ ratio a b S

def Upper (S : ℝ[X]) (x y u v g j n : ℝ) :=
  let f := Chord.dist x y
  ratio x y S < y / x * (f u ^ 2 * f v ^ 2 * (f j * f g * f n))

theorem eval_pos (h : Split S J u v) {t : ℝ} (ht : 0 < S.eval t) : 0 < J.eval t := by
  rw [h.factor] at ht
  exact pos_of_mul_pos_left (pos_of_mul_pos_left ht (sq_nonneg _)) (sq_nonneg _)

theorem first_grows (h : Split S J u v) (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hu : b < u) (huv : u < v) (hv : v < g) (hj : g ≤ j)
    (hs : 0 < S.eval a) (he : Lower S a b u v r g j) :
    J.eval a / a < J.eval b / b := by
  let f := Chord.dist a b
  have h₁ := hr.trans ha
  have h₂ := h₁.trans hab
  have ht : b/a < f r := by
    rw [show f r = |b-r|/|a-r| from rfl,abs_of_pos (sub_pos.mpr (ha.trans hab)),
      abs_of_pos (sub_pos.mpr ha),div_lt_div_iff₀ h₁ (sub_pos.mpr ha)]
    linarith only [mul_pos (sub_pos.mpr hab) hr]
  have hp := (Middle.dist_small hab hu).1
  have hq := (Middle.dist_small hab (hu.trans huv)).1
  have hd := mul_le_mul (right hab hu (huv.trans hv).le)
    (right hab (hu.trans huv) (hv.le.trans hj)) hq.le
    (Middle.dist_small hab (hu.trans (huv.trans hv))).1.le
  have hg := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg ht hd (mul_pos hp hq)
    (Middle.dist_pos ha hab).le
  have h₃ : b/a < ratio a b J := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hp hq).le
    apply lt_of_mul_lt_mul_right _ (mul_pos hp hq).le
    unfold Lower at he
    rw [h.ratio_eq] at he
    have hh := mul_lt_mul_of_pos_right hg (mul_pos hp hq)
    dsimp only [f] at hh he ⊢
    linarith only [hh,he]
  rw [ratio,abs_of_nonneg (h.ray.nonneg b h₂.le),abs_of_pos (eval_pos h hs),
    div_lt_div_iff₀ h₁ (eval_pos h hs)] at h₃
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [h₃]

theorem last_falls (h : Split S J u v) (hu : 0 < u) (huv : u < v) (hv : v < x)
    (hxy : x < y) (hg : y < g) (hj : g ≤ j) (hn : g < n)
    (hs : 0 < S.eval x) (he : Upper S x y u v g j n) :
    J.eval y / y < J.eval x / x := by
  have hx := hu.trans (huv.trans hv)
  have hy := hx.trans hxy
  have hp := Middle.dist_pos (huv.trans hv) hxy
  have hq := Middle.dist_pos hv hxy
  have h₁ := Middle.dist_small hxy (hg.trans_le hj)
  have h₂ := Middle.dist_small hxy hg
  have h₃ := Middle.dist_small hxy (hg.trans hn)
  have h₄ := mul_lt_one_of_nonneg_of_lt_one_left h₁.1.le h₁.2 h₂.2.le
  have h₅ := mul_lt_one_of_nonneg_of_lt_one_left (mul_pos h₁.1 h₂.1).le h₄ h₃.2.le
  have ht : ratio x y J < y/x := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (pow_pos hp 2) (pow_pos hq 2)).le
    unfold Upper at he
    rw [h.ratio_eq] at he
    have hh := mul_lt_mul_of_pos_left h₅
      (mul_pos (div_pos hy hx) (mul_pos (pow_pos hp 2) (pow_pos hq 2)))
    linarith only [he,hh]
  rw [ratio,abs_of_nonneg (h.ray.nonneg y hy.le),abs_of_pos (eval_pos h hs),
    div_lt_div_iff₀ (eval_pos h hs) hx] at ht
  rw [div_lt_div_iff₀ hy hx]
  linarith only [ht]

end
end SPR.N8.Twin
