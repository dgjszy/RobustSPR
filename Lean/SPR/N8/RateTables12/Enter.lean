import SPR.N8.RateTables12.Point

/-!
# Undoing the six rational substitutions
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


namespace Chart

def Covers (p : Chart) (Z e b r y w : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ y ∧ y < 1 ∧ 0 ≤ w ∧
  (match p with
    | A => 4 * r / (5 + 5 * r)=Z
    | B => (4 + 5 * r) / (5 + 5 * r)=Z
    | C | D => (5 + 6 * r) / (5 + 5 * r)=Z
    | E | F => (6 + r) / 5=Z) ∧
  (match p with
    | A => (2 + w) / (Z * (1 + Z))=b
    | B | C | D => (31 - 11 * Z + w) / 16=b
    | E => (Z * (1 + Z) + y + w) / (Z * (1 + Z))=b
    | F => (Z * (1 + Z) + (1 + y * (Z - 1)) + w) / (Z * (1 + Z))=b) ∧
  (match p with
    | A | B => y=e
    | C | E => y / Z=e
    | D | F => (1 + y * (Z - 1)) / Z=e)

theorem enter {p : Chart} {Z e b r y w t s T : ℝ} (hz : 0 < Z) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hs' : s < 1) (hT : 0 ≤ T) (hT' : T < 1) (h : p.Covers Z e b r y w) :
    0 ≤ expression p.upper Z e b t s T := by
  obtain ⟨hr, hy, hy', hw, hz', hb, he⟩ := h
  have h₀ : ∀ i, 0 ≤ vec r (liftUnit y) w t (liftUnit s) (liftUnit T) i := by
    intro i
    rcases i with _|_|_|_|_|_|i
    · exact hr
    · exact lift_pos hy hy'
    · exact hw
    · exact ht
    · exact lift_pos hs hs'
    · exact lift_pos hT hT'
    · exact le_rfl
  have h₁ : 0 ≤ value (vec r (liftUnit y) w t (liftUnit s) T)
      ((unit 4).clear (p.band.clear ((unit 1).clear p.input))) := by
    apply unit_undo (i := 5) hT hT' rfl _ (table_nonneg p _ h₀)
    funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]
  have h₂ : 0 ≤ value (vec r (liftUnit y) w t s T)
      (p.band.clear ((unit 1).clear p.input)) := by
    apply unit_undo (i := 4) hs hs' rfl _ h₁
    funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]
  have ha (a b : Expr) (x : ℕ → ℝ) : value x (a + b) = value x a + value x b := rfl
  have hm (a b : Expr) (x : ℕ → ℝ) : value x (a * b) = value x a * value x b := rfl
  have hu (a b : Expr) (x : ℕ → ℝ) : value x (a - b) = value x a - value x b := rfl
  have hn (i : ℕ) (x : ℕ → ℝ) : value x (OfNat.ofNat i : Expr) = (i : ℝ) := rfl
  have h₃ : 0 ≤ value (vec Z (liftUnit y) w t s T) ((unit 1).clear p.input) := by
    refine undo (i := 0) (a := Z) (by cases p <;> rfl) ?_ ?_ ?_ h₂
    · cases p <;> norm_num [band, ha, hm, hn, value, vec] <;> positivity
    · cases p <;> norm_num [band, ha, hm, hn, value, vec] <;> exact hz'
    · funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]
  have h₄ : 0 ≤ value (vec Z y w t s T) p.input := by
    apply unit_undo (i := 1) hy hy' rfl _ h₃
    funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]
  have h₅ : 0 ≤ value (vec Z y b t s T) (p.first.clear (original p.upper)) := by
    refine undo (i := 2) (a := b) (c := p.second) (by cases p <;> rfl) ?_ ?_ ?_ h₄
    · cases p <;> norm_num [second, ha, hm, hn, value, vec] <;> positivity
    · cases p <;> norm_num [second, num, upper, ha, hu, hm, hn, value, vec] <;> exact hb
    · funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]
  rw [← actual]
  refine undo (i := 1) (a := e) (by cases p <;> rfl) ?_ ?_ ?_ h₅
  · cases p <;> norm_num [first, hn, value, vec] <;> exact hz
  · cases p <;> norm_num [first, num, upper, ha, hu, hm, hn, value, vec] <;> exact he
  · funext i;rcases i with _|_|_|_|_|_|i <;> simp [vec]

end Chart

end
end SPR.N8.RateTables12
