import SPR.N9.Pole.Rates

/-!
# The central price if the terminal residue is nonpositive
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {p : ℝ[X]} {a b c d u v w y j e n r K : ℝ}

namespace Expansion

variable (H : Expansion p a y e n r)
include H

theorem residue_neg (hy : c < y) (hp : 0 < p.eval y) (hc : 0 < c)
    (hz : n + r * (y - c) ≤ 0) : r < 0 := by
  have hn : 0 < n := pos_of_mul_pos_left (pos_of_mul_pos_left (H.last.trans_gt hp)
    (hc.trans hy).le) (sq_nonneg _)
  exact neg_of_mul_neg_left (by linarith only [hz,hn] : r * (y - c) < 0) (sub_pos.mpr hy).le

theorem mass (ha : 0 < a) (hc : a < c) (hu : c < u) (hy : u < y)
    (hp : 0 < p.eval y) (h₀ : 0 < p.eval 0) (h₁ : 0 < p.eval a) (hq : 0 ≤ p.coeff 5)
    (hK : p.coeff 4 + 2 * (c + y) * p.coeff 5 ≤ K)
    (hs : value p y a < (u - a) * slope p y a)
    (hz : n + r * (y - c) ≤ 0) :
    p.eval c < K*(c*(2*c+(y - c))*(y - c)^2) := by
  have hA : 0 < value p y a := div_pos h₁ (poles_pos ha (hc.trans (hu.trans hy)))
  have hB := pos_of_mul_pos_right (hA.trans hs) (sub_pos.mpr (hc.trans hu)).le
  have hE := H.ep h₀
  have hR := H.residue_neg (hu.trans hy) hp (ha.trans hc) hz
  have h₂ := sub_pos.mpr hc
  have h₃ := ha.trans hc
  have h₄ := sq_pos_of_pos (sub_pos.mpr (hu.trans hy))
  have h₅ := mul_nonneg hq h₂.le
  have h₆ : slope p y a + p.coeff 5*(c-a) + e < K := by
    linarith only [hK,H.fourth,hR,h₅]
  have hm := mul_pos (mul_pos h₃ (show 0 < c+u-2*a by linarith only [hc,hu])) h₄
  calc
    _ < c*(y - c)^2*(slope p y a*(c+u-2*a)+p.coeff 5*(c-a)^2+e*(c-a)) := by
      rw [H.read]
      linarith only [mul_lt_mul_of_pos_left hs (mul_pos h₃ h₄),
        mul_pos (mul_pos (mul_pos hE ha) h₂) h₄,
        mul_nonpos_of_nonneg_of_nonpos (mul_pos h₃ (sq_pos_of_pos h₂)).le hz]
    _ ≤ (slope p y a+p.coeff 5*(c-a)+e)*(c*(c+u-2*a)*(y - c)^2) := by
      linarith only [mul_nonneg (mul_nonneg (mul_pos h₃ h₄).le
        (add_nonneg h₅ hE.le)) (sub_pos.mpr (hc.trans hu)).le]
    _ < K*(c*(c+u-2*a)*(y - c)^2) := mul_lt_mul_of_pos_right h₆ hm
    _ < _ := by
      have hK' : 0 < K := (add_pos (add_pos_of_pos_of_nonneg hB h₅) hE).trans h₆
      apply mul_lt_mul_of_pos_left _ hK'
      apply mul_lt_mul_of_pos_right _ h₄
      apply mul_lt_mul_of_pos_left _ h₃
      linarith only [hy,ha]

end Expansion

end
end SPR.N9.Pole

