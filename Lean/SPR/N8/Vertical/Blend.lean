import SPR.N8.Vertical.Bounds

/-!
# Five comparisons for a homogeneous quartic pair
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (h1 h2 h3 h4 l1 l2 l3)

theorem four {c t a b d e p q m n : Fr} {C T A B D E P Q M N : ℝ}
    (hc : Lo c C) (ht : Hi t T) (ha : Hi a A) (hb : Hi b B)
    (hd : Lo d D) (he : Lo e E) (hp : Lo p P) (hq : Lo q Q)
    (hm : Hi m M) (hn : Hi n N) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ok : right4 c t a b d e p q m n = true) :
    4 * (T * X + Y) * (A * X + B * Y) ^ 2 * (M * X + N * Y) ≤
      C * (D * X + E * Y) ^ 3 * (P * X + Q * Y) := by
  simp only [right4,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := ok
  have hv := (ha.pow 2).add (((h2.mul ht).mul ha).mul hb)
  have hw := ((h2.mul ha).mul hb).add (ht.mul (hb.pow 2))
  have hh₀ := ((((h4.mul ht).mul (ha.pow 2)).mul hm)).check
    ((hc.mul (hd.pow 3)).mul hp) h₀
  have hh₁ := (h4.mul ((hv.mul hm).add ((ht.mul (ha.pow 2)).mul hn))).check
    (hc.mul ((((l3.mul (hd.pow 2)).mul he).mul hp).add ((hd.pow 3).mul hq))) h₁
  have hh₂ := (h4.mul ((hw.mul hm).add (hv.mul hn))).check
    (hc.mul ((((l3.mul hd).mul (he.pow 2)).mul hp).add
      (((l3.mul (hd.pow 2)).mul he).mul hq))) h₂
  have hh₃ := (h4.mul (((hb.pow 2).mul hm).add (hw.mul hn))).check
    (hc.mul (((he.pow 3).mul hp).add (((l3.mul hd).mul (he.pow 2)).mul hq))) h₃
  have hh₄ := ((h4.mul (hb.pow 2)).mul hn).check ((hc.mul (he.pow 3)).mul hq) h₄
  linarith only [mul_le_mul_of_nonneg_right hh₀ (show 0 ≤ X^4 by positivity),
    mul_le_mul_of_nonneg_right hh₁ (show 0 ≤ X^3*Y by positivity),
    mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ X^2*Y^2 by positivity),
    mul_le_mul_of_nonneg_right hh₃ (show 0 ≤ X*Y^3 by positivity),
    mul_le_mul_of_nonneg_right hh₄ (show 0 ≤ Y^4 by positivity)]

end Test

end
end SPR.N8.Vertical
