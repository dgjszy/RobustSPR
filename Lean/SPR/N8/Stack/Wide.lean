import Mathlib.Tactic

/-!
# Width constraint from three distinct interior positions

We use the earlier root, the contact and the later root. This avoids
taking a limit of two coincident evaluation points.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace TrueCuts

def f (r h z t : ℝ) := (t+r)*t*(t-h)*(t-h-z)

variable {a b g h z r : ℝ}

def level (b g h z r : ℝ) :=
  (r - b) * b * (h + b) * (z + h + b) < (r + g + h) * (g + h) * g * (z - g)

def chord (a b g h z r : ℝ) :=
  (h + g + b) * f r h z (-b - a) + a * f r h z (h + g) < (h + g + b + a) * f r h z (-b)

theorem direct (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hh : 0 < h) (hz : g < z)
    (hr : r ≤ z) (he : chord a b g h z r) :
    2 * b * (b + h) + (max 0 (b - g)) ^ 2 < z * (z + h) := by
  let q := 2*b*(b+h)+(b-g)^2-z*(z+h)+(z-r)*(2*b+h+z-g)+a*(3*b+h-g+z-r+a)
  have hm : q < 0 := by
    apply neg_of_mul_neg_right _ (show 0 ≤ a*(h+g+b)*(h+g+b+a) by positivity)
    exact (show a*(h+g+b)*(h+g+b+a)*q =
        (h+g+b)*f r h z (-b-a)+a*f r h z (h+g)-(h+g+b+a)*f r h z (-b)
      by unfold f q; ring).trans_lt (sub_neg.mpr he)
  have ht := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 2*b+h+z-g+a by linarith only [ha,hb,hh,hz])
  have hp := mul_pos ha (show 0 < 2*b+h by positivity)
  unfold q at hm
  rcases le_total b g with hu|hu
  · rw [max_eq_left (sub_nonpos.mpr hu)]
    linarith only [hm,ht,hp,sq_nonneg (a+b-g),sq_nonneg a,sq_nonneg (b-g)]
  · rw [max_eq_right (sub_nonneg.mpr hu)]
    linarith only [hm,ht,hp,mul_pos ha (show 0 < b-g+a by linarith only [ha,hu])]

theorem other (hb : 0 < b) (hg : 0 < g) (hh : 0 < h) (hz : g < z) (hr : z < r)
    (he : ∀ c, 0 < c → c ≤ b → level c g h z r) :
    2 * b * (b + h) + (max 0 (b - g)) ^ 2 < z * (z + h) := by
  have ht : b < g := by
    by_contra! hv
    have hc := he g hg hv
    unfold level at hc
    linarith only [hc,mul_pos (mul_pos (mul_pos hg (add_pos hh hg)) (sub_pos.mpr hr))
      (show 0 < 2*g+h by positivity)]
  have hc := he b hb le_rfl
  have hs : level b g h z z := by
    unfold level at hc ⊢
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r+g+h by linarith only [hr,hz,hg,hh])
    have hu := mul_pos (mul_pos (sub_pos.mpr hr) (show 0 < b+g+h by positivity))
      (mul_pos (mul_pos hb (add_pos hh hb)) (show 0 < z+h+b by linarith only [hz,hg,hh,hb]))
    linarith only [hu,mul_lt_mul_of_pos_left hc (show 0 < z+g+h by linarith only [hz,hg,hh])]
  rw [max_eq_left (sub_nonpos.mpr ht.le)]
  unfold level at hs
  have hx : b*(b+h)+g*(g+h) < z*(z+h) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr ht)
      (show 0 < b+g+h by positivity)).le
    linarith only [hs]
  linarith only [hx,mul_pos (sub_pos.mpr ht) (show 0 < b+g+h by positivity)]

end TrueCuts

end
end SPR.N8.Stack
