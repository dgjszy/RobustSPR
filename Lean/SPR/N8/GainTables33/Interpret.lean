import SPR.N8.GainTables33.Charts
import SPR.N8.Panels.Invert

/-!
# Translating the checked coefficients to the original five distances
-/

namespace SPR.N8.GainTables33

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
      @formula ℝ _ _ _ _ (numeral 1) (numeral 2) (numeral 4) q z d t u w := by
    cases q <;> rfl
  rw [h 1 Nat.cast_one, h 2 (by norm_num), h 4 (by norm_num)] at he
  exact he

namespace Panel


def InChart (p : Panel) (z D : ℝ) : Prop :=
  ∃ r d : ℝ, 0 ≤ r ∧ 0 ≤ d ∧ ∀ t u w : ℝ,
    0 < value (vec r d t u w) p.coord.b ∧
    p.coord.pointAt (vec r d t u w) = vec z d t u w ∧
    0 < value (vec z d t u w) p.depth.b ∧
    p.depth.pointAt (vec z d t u w) = vec z D t u w

/-- Remove the positive degree elevation in the fourth variable. -/
theorem undo {r : Row Expr} {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : let c : Expr := (1 + (.var 3 : Expr)) ^ 2
         (Row.mk (r.I * c) (r.J * c) (r.K * c)).eval x |>.Good) :
    (r.eval x).Good := by
  dsimp only at h
  let k := (1 + x 3) ^ 2
  have hk : 0 < k := pow_pos (add_pos_of_pos_of_nonneg one_pos (hx 3)) 2
  have hu : Safe (value x r.I * k - value x r.J * k - value x r.K * k)
    (value x r.J * k) (value x r.K * k) := by
    have he : value x (1 : Expr) = 1 := by change ((1 : ℕ) : ℝ) = 1;norm_num
    change Safe (value x r.I * ((value x (1:Expr) + x 3) ^ 2) -
      value x r.J * ((value x (1:Expr) + x 3) ^ 2) - value x r.K * ((value x (1:Expr) + x 3) ^ 2))
      (value x r.J * ((value x (1:Expr) + x 3) ^ 2))
        (value x r.K * ((value x (1:Expr) + x 3) ^ 2)) at h
    rw [he] at h
    exact h
  rw [← sub_mul, ← sub_mul] at hu
  exact hu.cancel hk

theorem apply_chart {p : Panel} {z D w t u : ℝ} (hv : p.Verified)
    (hc : p.InChart z D) (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (formula p.kind z D t u w).Good := by
  obtain ⟨r, d, hr, hd, H⟩ := hc
  obtain ⟨a, b, c, e⟩ := H t u w
  have h := p.coord.spec a _
    (undo (r := p.coord.apply (p.depth.apply (raw p.kind))) (Panels.nonneg hr hd ht hu hw)
    (hv.good _ (Panels.nonneg hr hd ht hu hw)))
  rw [b] at h
  have h' := p.depth.spec c _ h
  rwa [e, actual] at h'

end Panel

end
end SPR.N8.GainTables33
