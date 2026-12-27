import SPR.N8.Fee33.Checks

/-!
# Evaluating the five coefficient tests
-/

namespace SPR.N8.Fee33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

private theorem cast (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) :
    numeral i = h := by
  cases h
  exact congrArg OfNat.mk e


theorem small_eval (a b : Bool) (z D w : ℝ) :
    value (Quad.mk z D w 0).vec (smallRow a b) = small a b z D w := by
  have he : value (Quad.mk z D w 0).vec (smallRow a b) =
      @small ℝ _ _ _ _ (numeral 1) (numeral 4) a b z D w := by
    cases a <;> cases b <;> rfl
  rw [cast 1 Nat.cast_one, cast 4 (by norm_num)] at he
  exact he

theorem large_eval (z v w : ℝ) :
    value (Quad.mk z v w 0).vec largeRow = large z v w := by
  have he : value (Quad.mk z v w 0).vec largeRow =
      @large ℝ _ _ _ _ (numeral 1) (numeral 4) (numeral 8) (numeral 9) z v w := by
    rfl
  rw [cast 1 Nat.cast_one, cast 4 (by norm_num), cast 8 (by norm_num),
    cast 9 (by norm_num)] at he
  exact he

theorem small_nonneg (a b : Bool) {z D w : ℝ} (hz : 0 < z) (hz' : z < 1 / 3)
    (hd : 0 < D) (hd' : D < 3 / 8) (hc : if a then 2 / 7 ≤ D else D < 2 / 7)
    (hw : 0 ≤ w) (hw' : w < 1) : 0 ≤ small a b z D w := by
  rw [← small_eval]
  apply checked_spec _ (small_checked a b)
  cases a <;> norm_num [Inside, window, Span.Has, Small33.unit] at hc ⊢ <;>
    constructor <;> first
    | exact ⟨by positivity, by linarith⟩
    | exact ⟨⟨by linarith, by linarith⟩, hw, hw'⟩

theorem large_nonneg {z v w : ℝ} (hz : 1 / 3 ≤ z) (hz' : z < 8 / 9)
    (hv : 0 < v) (hv' : v < 1 / 18) (hw : 0 ≤ w) (hw' : w < 1) :
    0 ≤ large z v w := by
  rw [← large_eval]
  apply checked_spec _ large_checked
  norm_num [Inside, triangle, Span.Has, Small33.unit]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩, hw, hw'⟩

end
end SPR.N8.Fee33
