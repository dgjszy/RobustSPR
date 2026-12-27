import SPR.N8.Panels.Charts

/-!
# Real values of the five polynomial rows and their scaled versions
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

/-- Coordinate order used by the coefficient test. -/
def vec (z d t u w : ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => d
  | 2 => t
  | 3 => u
  | 4 => w
  | _ => 0

theorem nonneg {z d t u w : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hw : 0 ≤ w) : ∀ i, 0 ≤ vec z d t u w i := by
  rintro (_|_|_|_|_|i)
  · exact hz
  · exact hd
  · exact ht
  · exact hu
  · exact hw
  · exact le_rfl

private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

theorem actual (q : Kind) (z d t u w : ℝ) :
    (raw q).eval (vec z d t u w) = formula q z d t u w := by
  have h (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : numeral i = h := by
    cases h
    exact congrArg OfNat.mk e
  have he : (raw q).eval (vec z d t u w) =
      @formula ℝ _ _ _ _ (numeral 1) (numeral 2) (numeral 3) (numeral 4) (numeral 0)
        q z d t u w := by
    cases q <;> rfl
  rw [h 0 Nat.cast_zero, h 1 Nat.cast_one, h 2 (by norm_num),
    h 3 (by norm_num), h 4 (by norm_num)] at he
  exact he

def corner (x : ℕ → ℝ) (i : ℕ) := if i = 1 ∨ i = 2 then 0 else x i

theorem face_eval (x : ℕ → ℝ) (e : Expr) : value x (face e) = value (corner x) e := by
  induction e with
  | var i =>
    by_cases h : i = 1 ∨ i = 2 <;> simp [face, h, value, corner]
  | num _ | natCast _ | intCast _ => simp [face, value]
  | add e f ih jh | sub e f ih jh | mul e f ih jh => simp [face, value, ih, jh]
  | neg e ih | pow e n ih => simp [face, value, ih]

theorem corner_vec (r d t u w : ℝ) :
    corner (vec r d t u w) = vec r 0 0 u w := by
  funext i
  rcases i with _|_|_|_|_|i <;> simp [corner, vec]

theorem restore {r : Row ℝ} {j : ℝ} (h : Row.Good { r with J := r.J - j }) (hj : 0 ≤ j) :
    r.Good := by
  have ha : Safe (-j) j 0 := ⟨hj, le_rfl, by simpa using neg_nonpos.mpr hj⟩
  dsimp only [Row.Good] at h ⊢
  convert h.add ha using 1 <;> ring

theorem positiveJ {c : Change} {x : ℕ → ℝ} {r : Row Expr}
    (hb : 0 < value x c.b) (h : 0 ≤ (r.eval (c.pointAt x)).J) :
    0 ≤ ((c.apply r).eval x).J := by
  have hj : SPR.N6.Tail.SyntaxBounds.syntaxDegree r.J c.i ≤ c.degree r :=
    le_max_of_le_right (le_max_left _ _)
  dsimp only [Change.apply, Row.eval]
  rw [c.full_spec hb _ hj]
  exact mul_nonneg h (pow_pos hb _).le

end
end SPR.N8.Panels
