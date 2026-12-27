import SPR.N9.Fold.Transform

/-!
# A positive price multiplier and a nonnegative angular multiplier
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

theorem arc_pos {x a b c : ℝ} (h : LowJet.Unit x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ arc x a b c :=
  mix_nonneg h (mix_nonneg h ha hb) (mix_nonneg h hb hc)

theorem plate_pos (s : Plate) {a b c : ℝ} (ha : LowJet.Unit a)
    (hb : LowJet.Unit b) (hc : LowJet.Unit c) : 0 ≤ plate s a b c := by
  have he (w : Strip) : 0 ≤ strip w c :=
    arc_pos hc (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf (w : Face) : 0 ≤ face w b c := mix_nonneg hb (he _) (he _)
  exact arc_pos ha (hf _) (hf _) (hf _)

structure Box (v a b c : ℝ) : Prop where
  h₀ : LowJet.Unit v
  h₁ : LowJet.Unit a
  h₂ : LowJet.Unit b
  h₃ : LowJet.Unit c

def args (v a b Y s H m n : ℝ) : ℕ → ℝ
  | 0 => v
  | 1 => a
  | 2 => b
  | 3 => Y
  | 4 => s
  | 5 => H
  | 6 => m
  | 7 => n
  | _ => 0

theorem readMult (k : Mult) (v a b c : ℝ) :
    value (pt v a b c 0 0) (k.read (.var 0) (.var 1) (.var 2) (.var 3)) =
      k.read v a b c := by
  cases k <;> rfl

namespace Box
variable {v a b c : ℝ} (w : Box v a b c)
include w

theorem pos (s : Cube) : 0 ≤ linear s v a b c :=
  mix_nonneg w.h₀ (s.1.nonneg w.h₁ w.h₂ w.h₃) (s.2.nonneg w.h₁ w.h₂ w.h₃)

theorem nonneg (k : Mult) : 0 ≤ k.read v a b c := by
  cases k with
  | linear s => exact w.pos s
  | quadratic x y =>
    exact mix_nonneg w.h₀ (plate_pos x w.h₁ w.h₂ w.h₃) (plate_pos y w.h₁ w.h₂ w.h₃)
end Box
end
end SPR.N9.Fold
