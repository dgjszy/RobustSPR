import SPR.N8.AngularTables33.Bound

/-!
# Reading the controls at arbitrary physical arguments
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


theorem test_eval (a : Bool) (D b H w : ℝ) :
    let x := (Quad.mk D b H w).vec
    (value x (rows a).1, value x (rows a).2.1, value x (rows a).2.2) =
      test a D b H w := by
  let x := (Quad.mk D b H w).vec
  have he : (value x (rows a).1, value x (rows a).2.1, value x (rows a).2.2) =
      @test ℝ _ _ _ _ (numeral 0) (numeral 1) (numeral 2) (numeral 4) a D b H w := by
    cases a <;> rfl
  rw [cast 0 Nat.cast_zero, cast 1 Nat.cast_one, cast 2 (by norm_num),
    cast 4 (by norm_num)] at he
  exact he

theorem controls_nonneg (a : Bool) {D b H w : ℝ} (hd : 0 < D) (hd' : D < 1)
    (ha : if a then 1 / 2 ≤ D else D < 1 / 2)
    (hb : 0 < b) (hb' : b < 1) (hh : 0 < H) (hh' : H < 1)
    (hw : 0 < w) (hw' : w < 1) :
    let t := control a D b H w
    0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 := by
  have hs : Inside (region a) ⟨D, b, H, w⟩ := by
    cases a <;> norm_num [region, Inside, Span.Has, Small33.unit] at ha ⊢ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨hb.le, hb'⟩, ⟨hh.le, hh'⟩, hw.le, hw'⟩
  let t := test a D b H w
  have he : 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 := by
    dsimp only [t]
    rw [← test_eval]
    exact ⟨checked_spec hs (zero_checked a), checked_spec hs (middle_checked a),
      checked_spec hs (one_checked a)⟩
  exact ⟨he.1, he.2.1, nonneg_of_mul_nonneg_right he.2.2 (add_pos one_pos hw)⟩

end
end SPR.N8.AngularTables33
