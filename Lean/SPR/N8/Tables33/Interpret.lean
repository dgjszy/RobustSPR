import SPR.N8.Tables33.Charts
import SPR.N8.Panels.Invert

/-!
# Inverting the three positive changes of variables
-/

namespace SPR.N8.Tables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

open Panels (vec)

private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

theorem actual (q : Kind) (z d t u w : ℝ) :
    (raw q).eval (vec z d t u w) = formula q z d t u w := by
  have h (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : numeral i = h := by
    cases h
    exact congrArg OfNat.mk e
  have he : (raw q).eval (vec z d t u w) =
      @formula ℝ _ _ _ _ (numeral 0) (numeral 1) (numeral 2) q z d t u w := by
    cases q <;> rfl
  rw [h 0 Nat.cast_zero, h 1 Nat.cast_one, h 2 (by norm_num)] at he
  exact he

namespace Panel

theorem setM {c : Change} (hi : c.i = 4) (z d t u m w : ℝ)
    (he : value (vec z d t u w) c.a / value (vec z d t u w) c.b = m) :
    c.pointAt (vec z d t u w) = vec z d t u m := by
  rw [Change.pointAt, hi, he]
  funext i
  rcases i with _|_|_|_|_|i <;> simp [vec]

/-- A point in the raw domain before any rational substitution. -/
def InChart (p : Panel) (z D m : ℝ) : Prop :=
  ∃ r d w : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ 0 ≤ w ∧ ∀ t u : ℝ,
    0 < value (vec r d t u w) p.coord.b ∧
    p.coord.pointAt (vec r d t u w) = vec z d t u w ∧
    0 < value (vec z d t u w) p.span.b ∧
    p.span.pointAt (vec z d t u w) = vec z d t u m ∧
    0 < value (vec z d t u m) p.depth.b ∧
    p.depth.pointAt (vec z d t u m) = vec z D t u m

theorem apply_chart {p : Panel} {z D m t u : ℝ} (hv : p.Verified)
    (hc : p.InChart z D m) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (formula p.kind z D t u m).Good := by
  obtain ⟨r, d, w, hr, hd, hw, H⟩ := hc
  obtain ⟨a, b, c, e, f, g⟩ := H t u
  have h := p.coord.spec a _ (hv.good _ (Panels.nonneg hr hd ht hu hw))
  rw [b] at h
  have h' := p.span.spec c _ h
  rw [e] at h'
  have h'' := p.depth.spec f _ h'
  rwa [g, actual] at h''

theorem enter (p : Panel) {z D m r d w : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hz : 0 < z ∨ p = E)
    (a : match p with
    | A | B => 3 * r / (5 + 5 * r) = z
    | C | Panel.D => (3 + 5 * r) / (5 + 5 * r) = z
    | E => 2 * r / (5 + 5 * r) = z
    | F => (4 + 7 * r) / (4 + 4 * r) = z
    | G | H => (7 + 12 * r) / (4 + 4 * r) = z
    | I => 3 + r = z)
    (b : match p with
    | C | Panel.D => (1 - z ^ 2) * w / (z * (1 + w)) = m
    | E => 2 * w / (5 + 5 * w) = m
    | _ => w / (1 + w) = m)
    (c : match p with
    | A | B | C | Panel.D => 1 - z + d = D
    | E | I => d = D
    | F => (m + d * (1 + z + m)) / (1 + z + m) = D
    | G => d / (1 + d) = D
    | H => 1 + d = D) :
    p.InChart z D m := by
  refine ⟨r, d, w, hr, hd, hw, ?_⟩
  intro t u
  have ha (e f : Expr) (x : ℕ → ℝ) : value x (e + f) = value x e + value x f := rfl
  have hm' (e f : Expr) (x : ℕ → ℝ) : value x (e * f) = value x e * value x f := rfl
  have hn (i : ℕ) (x : ℕ → ℝ) : value x (OfNat.ofNat i : Expr) = (i : ℝ) := rfl
  refine ⟨?_, Panels.Panel.setZ (by cases p <;> rfl) _ _ _ _ _ _ ?_, ?_,
    setM (by cases p <;> rfl) _ _ _ _ _ _ ?_, ?_,
    Panels.Panel.setD (by cases p <;> rfl) _ _ _ _ _ _ ?_⟩
  all_goals
    cases p <;> simp only [coord, span, depth, ha, hm', hn, Nat.cast_one, Nat.cast_ofNat,
      value, vec, div_one] at a b c ⊢
  all_goals
    first | assumption | positivity | rcases hz with hz|hz <;> first | contradiction | positivity

end Panel

end
end SPR.N8.Tables33
