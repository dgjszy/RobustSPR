import SPR.N9.Pole.Advance

/-!
# The last physical zero compared with the end of the double pole expansion
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {a b u v w y z e n r A B : ℝ}

private theorem scale {f q s T D : ℝ} (hf : 0 < f) (hq : 0 ≤ q) (hz : 0 < z)
    (hs : s < z * f) (hT : 0 ≤ T) (hD : D < T) :
    q*z+D+2*q*s < (q*z+T)*(1+f)^2 := by
  linarith only [hD,mul_le_mul_of_nonneg_left hs.le hq,
    mul_nonneg (mul_nonneg hq hz.le) (sq_nonneg f),mul_nonneg hT (sq_nonneg f),
    mul_nonneg hT hf.le]

private theorem tail (ha : 0 < a) (hy : a < y) (hz : y < z)
    (hA : 0 < A) (hB : 0 < B) (hn : 0 ≤ n) (hr : r < 0) :
    B + e - r < outer a y e A B n r z := by
  have h₁ := sub_pos.mpr (hy.trans hz)
  have h₂ := sub_pos.mpr hz
  have h₃ := ha.trans hy
  have h₄ := h₃.trans hz
  have h₅ := mul_lt_mul_of_pos_left ((one_lt_div h₁).mpr (sub_lt_self z ha)) hB
  have h₆ := mul_lt_mul_of_pos_left ((one_lt_div h₂).mpr (sub_lt_self z h₃)) (neg_pos.mpr hr)
  unfold outer
  linarith only [h₅,h₆,mul_pos hA (div_pos h₄ (sq_pos_of_pos h₁)),
    mul_nonneg hn (div_pos h₄ (sq_pos_of_pos h₂)).le]

private theorem extra (hb : 0 < b) (hu : b < u) (hv : u < v) (hw : v < w)
    (hz : w < z) (hs : u + v < b + w) : b+w-u-v < z * fee b u v w z := by
  have h₁ := sub_pos.mpr (hu.trans (hv.trans (hw.trans hz)))
  have h₂ := sub_pos.mpr (hv.trans hw)
  have h₃ := sub_pos.mpr hw
  have h₄ := sub_pos.mpr hz
  have h₅ := hb.trans (hu.trans (hv.trans (hw.trans hz)))
  have hp : 0 < b+w-u-v := by linarith only [hs]
  rw [fee,mul_add]
  refine lt_add_of_lt_of_nonneg ?_ (by positivity)
  rw [← mul_div_assoc,lt_div_iff₀ h₁]
  linarith only [mul_pos hb hp]

theorem Expansion.exterior {p : ℝ[X]} (H : Expansion p a y e n r)
    (ha : 0 < a) (hb : a < b) (hu : b < u) (hv : u < v) (hw : v < w) (hy : w < y)
    (hz : y < z) (hs : u + v < b + w) (he : 0 < p.eval 0) (hp : 0 < p.eval a)
    (hn : 0 < p.eval y) (hq : 0 ≤ p.coeff 5) (hB : 0 < slope p y a) (hr : r < 0)
    (h : At p a b u v w y A B z) :
    p.coeff 5 * z + p.coeff 4 + 2 * p.coeff 5 * (a+b+w+y-u-v) < A*z+B := by
  have hh := hu.trans (hv.trans hw)
  have h₁ := hb.trans (hh.trans hy)
  have h₂ := ha.trans h₁
  have ht := tail (e := e) ha h₁ hz (div_pos hp (poles_pos ha h₁)) hB
    (H.nn hn.le ha h₁) hr
  have h₃ := (sub_pos.mpr (hr.trans (add_pos hB (H.ep he)))).trans ht
  rw [h.eq H hb hh hy hz]
  have h₄ := scale (fee_pos hs hu hv hw (hy.trans hz)) hq (h₂.trans hz)
    (extra (ha.trans hb) hu hv hw (hy.trans hz) hs) h₃.le ht
  convert! h₄ using 1
  linarith only [H.fourth]

end
end SPR.N9.Pole

