import SPR.N8.AngularTables33.RayTest

/-!
# Interpreting both parts of the angular margin
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

private theorem cast (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) :
    numeral i = h := by
  cases h
  exact congrArg OfNat.mk e


theorem ray_eval (a : Bool) (p : Part) (C u r m : ℝ) :
    value (Quad.mk C u r m).vec (rayRow a p) = formula a p C u r m := by
  have he : value (Quad.mk C u r m).vec (rayRow a p) =
      @formula ℝ _ _ _ _ (numeral 1) (numeral 2) (numeral 4) (numeral 8)
        (numeral 12) (numeral 13) a p C u r m := by
    cases a <;> cases p <;> rfl
  rw [cast 1 Nat.cast_one, cast 2 (by norm_num), cast 4 (by norm_num), cast 8 (by norm_num),
    cast 12 (by norm_num), cast 13 (by norm_num)] at he
  exact he

theorem formula_nonneg (a : Bool) (p : Part) {C u r m : ℝ} (hc : 0 < C) (hc' : C < 1)
    (hu : 0 < u) (hu' : u < 1) (hr : 0 ≤ r) (hr' : r < 1) (hm : 0 < m) (hm' : m < 1) :
    0 ≤ formula a p C u r m := by
  rw [← ray_eval]
  obtain ⟨h₁, h₂, h₃⟩ := ray_checked a p
  rcases lt_or_ge u (1 / 2) with hs|hs
  · apply checked_spec _ h₁
    norm_num [Inside, halves, Span.Has, Small33.unit]
    exact ⟨⟨hc.le, hc'⟩, ⟨by positivity, by linarith⟩, ⟨hr, hr'⟩, hm.le, hm'⟩
  rcases lt_or_ge r (1 / 12) with ht|ht
  · apply checked_spec _ h₂
    norm_num [Inside, Span.Has, Small33.unit]
    exact ⟨⟨hc.le, hc'⟩, ⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩, hm.le, hm'⟩
  · apply checked_spec _ h₃
    norm_num [Inside, Span.Has, Small33.unit]
    exact ⟨⟨hc.le, hc'⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hm.le, hm'⟩

end
end SPR.N8.AngularTables33
