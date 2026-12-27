import SPR.N8.Panels.Face

/-!
# Real chart coordinates and positive denominators
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

namespace Panel

/-- The two substitutions are undone in reverse order. -/
def InChart (p : Panel) (z D : ℝ) : Prop :=
  ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ ∀ t u w : ℝ,
    0 < value (vec r d t u w) p.coord.b ∧
    p.coord.pointAt (vec r d t u w) = vec z d t u w ∧
    0 < value (vec z d t u w) p.depth.b ∧
    p.depth.pointAt (vec z d t u w) = vec z D t u w

theorem setZ {c : Change} (hi : c.i = 0) (z r d t u w : ℝ)
    (he : value (vec r d t u w) c.a / value (vec r d t u w) c.b = z) :
    c.pointAt (vec r d t u w) = vec z d t u w := by
  rw [Change.pointAt, hi, he]
  funext i
  rcases i with _|_|_|_|_|i <;> simp [vec]

theorem setD {c : Change} (hi : c.i = 1) (z D d t u w : ℝ)
    (he : value (vec z d t u w) c.a / value (vec z d t u w) c.b = D) :
    c.pointAt (vec z d t u w) = vec z D t u w := by
  rw [Change.pointAt, hi, he]
  funext i
  rcases i with _|_|_|_|_|i <;> simp [vec]

theorem enter (p : Panel) {z D r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hz : 0 < z)
    (a : match p with
    | A | B => r / (3 + 3 * r) = z
    | C => (1 + 3 * r) / (3 + 3 * r) = z
    | Panel.D => 1 + r = z
    | E => r / (1 + r) = z
    | F => (4 + 9 * r) / (4 + 4 * r) = z
    | G => (9 + 4 * r) / 4 = z)
    (b : match p with
    | A => z * d / (1 + d) = D
    | B => (z + d) / (1 + (2 + z) * d) = D
    | C | Panel.D => d / ((2 + z) * (1 + d)) = D
    | E | F | G => (1 + (2 + z) * d) / (2 + z) = D) :
    p.InChart z D := by
  refine ⟨r, d, hr, hd, ?_⟩
  intro t u w
  have ha (e f : Expr) (x : ℕ → ℝ) : value x (e + f) = value x e + value x f := rfl
  have hm (e f : Expr) (x : ℕ → ℝ) : value x (e * f) = value x e * value x f := rfl
  have hn (i : ℕ) (x : ℕ → ℝ) : value x (OfNat.ofNat i : Expr) = (i : ℝ) := rfl
  refine ⟨?_, setZ (by cases p <;> rfl) _ _ _ _ _ _ ?_, ?_, setD (by cases p <;> rfl)
    _ _ _ _ _ _ ?_⟩
  all_goals
    cases p <;> simp only [coord, depth, ha, hm, hn, Nat.cast_one, Nat.cast_ofNat, value,
      vec, div_one] at *
  all_goals first | assumption | positivity

end Panel

end
end SPR.N8.Panels
