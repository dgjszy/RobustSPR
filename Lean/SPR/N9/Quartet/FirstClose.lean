import SPR.N9.Quartet.FirstPoly

/-!
# Signs of the two gain comparisons and the odd-width cost cannot coexist
-/

namespace SPR.N9.Quartet

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

namespace Seal


theorem incompatible {m p G Q a B t d y : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hd : 0 < d) (hy : 0 < y)
    (hp : p = 1 + m) (hg : G = m + 2 * t + d) (hq : Q = G + y)
    (ha : a = G + 2 * y) (hb : B = p + a)
    (hf : 8 * L p Q B a d * G < 2 * d * C m p Q t * (8 + 17 * Q))
    (hs : L p Q B a d < C m p Q t * (2 * d + (p + t) * Q * y * a))
    (hz : m ^ 2 * G * (p + t) < t * (p + Q)) : False := by
  have h : 0 ≤ form₁ m p G Q a B t d y := by
    rw [hb,ha,hq,hg,hp]
    simpa only [major,N,Nat.cast_ofNat,Nat.cast_one] using first_positive hm ht hd hy
  have hG : 0 < G := by rw [hg]; positivity
  have hQ : 0 < Q := by rw [hq]; positivity
  have hx : 0 < X₁ m t d y := by simp only [X₁,N,Nat.cast_ofNat]; positivity
  have hw : 0 < X₂ m t d y := by simp only [X₂,N,Nat.cast_ofNat]; positivity
  have hh := mul_neg_of_pos_of_neg (mul_pos hG hx) (sub_neg.mpr hf)
  have he := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ) < 5) (sq_pos_of_pos hG))
    (sub_neg.mpr hs)
  have hu := mul_pos (mul_pos (mul_pos hQ hd) hw) (sub_pos.mpr hz)
  simp only [form₁,N,Nat.cast_ofNat] at h
  exact (not_lt_of_ge h) (add_neg hh (mul_neg_of_pos_of_neg (by norm_num)
    (sub_neg.mpr (he.trans hu))))

end Seal

end
end SPR.N9.Quartet

