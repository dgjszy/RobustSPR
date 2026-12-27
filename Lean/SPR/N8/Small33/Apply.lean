import SPR.N8.Small33.Check

/-!
# Interpreting the short interval coefficient tests at actual arguments
-/

namespace SPR.N8.Small33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

private theorem cast (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) :
    numeral i = h := by
  cases h
  exact congrArg OfNat.mk e

theorem finite_eval (a : Bool) (C U w m : ℝ) :
    value (Quad.mk C U w m).vec (finiteRow a) = finite a C U w m := by
  have he : value (Quad.mk C U w m).vec (finiteRow a) =
      @finite ℝ _ _ _ _ (numeral 1) (numeral 7) (numeral 10) a C U w m := by
    cases a <;> rfl
  rw [cast 1 Nat.cast_one, cast 7 (by norm_num),
    cast 10 (by norm_num)] at he
  exact he

theorem flat_eval (a b : Bool) (C U m : ℝ) :
    value (Quad.mk C U m 0).vec (flatRow a b) = flat a b C U m := by
  have he : value (Quad.mk C U m 0).vec (flatRow a b) =
      @flat ℝ _ _ _ _ (numeral 1) (numeral 2) a b C U m := by
    cases a <;> cases b <;> rfl
  rw [cast 1 Nat.cast_one, cast 2 (by norm_num)] at he
  exact he

theorem finite_nonneg (a : Bool) {C U w m : ℝ} (hc : 0 < C) (hc' : C < 1)
    (hu : 0 < U) (hu' : U < 1) (hw : 0 < w) (hw' : w < 1)
    (hm : 0 < m) (hm' : m < 1) : 0 ≤ finite a C U w m := by
  rw [← finite_eval]
  rcases lt_or_ge (5 * U) 2 with h|h
  · apply checked_spec _ (finite_checked a).1
    norm_num [Inside, left, Span.Has, unit]
    exact ⟨⟨hc.le, hc'⟩, ⟨by positivity, h⟩, ⟨hw.le, hw'⟩, hm.le, hm'⟩
  · apply checked_spec _ (finite_checked a).2
    norm_num [Inside, right, Span.Has, unit]
    exact ⟨⟨hc.le, hc'⟩, ⟨h, by linarith⟩, ⟨hw.le, hw'⟩, hm.le, hm'⟩

theorem flat_nonneg (a b : Bool) {C U m : ℝ} (hc : 0 < C) (hc' : C < 1)
    (hu : 0 < U) (hu' : U < 1) (hm : 0 < m) (hm' : m < 1) : 0 ≤ flat a b C U m := by
  rw [← flat_eval]
  apply checked_spec _ (flat_checked a b)
  norm_num [Inside, cube, Span.Has, unit]
  exact ⟨⟨hc.le, hc'⟩, ⟨hu.le, hu'⟩, hm.le, hm'⟩

end
end SPR.N8.Small33
