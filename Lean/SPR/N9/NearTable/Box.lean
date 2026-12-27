import SPR.N9.NearTable.Formula

/-!
# Half-open four-dimensional domains and exact evaluation
-/

noncomputable section
namespace SPR.N9.NearTable

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone PeakCone

structure Box where
  c : Range
  b : Range
  m : Range
  w : Range

namespace Box
variable (p : Box) {C u m w : ℝ}

def Has (C u m w : ℝ) := p.c.Has C ∧ p.b.Has u ∧ p.m.Has m ∧ p.w.Has w

def check (i : Test) := Radix.check 4
  (p.w.expr 3 (p.m.expr 2 (p.b.expr 1 (p.c.expr 0 (raw i)))))

theorem good {i : Test} (h : p.check i) (a : p.Has C u m w) :
    0 ≤ form i C u m w := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := a
  rw [← raw_value]
  apply p.c.use_at (i := 0) (y := args (p.c.pre C) u m w) h₀ rfl
    (by rintro (_|_|_|j) hj; contradiction; rfl; rfl; cases j <;> rfl)
  apply p.b.use_at (i := 1) (y := args (p.c.pre C) (p.b.pre u) m w) h₁ rfl
    (by rintro (_|_|_|j) hj; rfl; contradiction; rfl; cases j <;> rfl)
  apply p.m.use_at (i := 2) (y := args (p.c.pre C) (p.b.pre u) (p.m.pre m) w) h₂ rfl
    (by rintro (_|_|_|j) hj; rfl; rfl; contradiction; cases j <;> rfl)
  apply p.w.use_at (i := 3)
    (y := args (p.c.pre C) (p.b.pre u) (p.m.pre m) (p.w.pre w)) h₃ rfl
    (by rintro (_|_|_|_|j) hj; rfl; rfl; rfl; contradiction; cases j <;> rfl)
  apply Radix.sound h
  rintro (_|_|_|_|j)
  · exact p.c.pre_pos h₀
  · exact p.b.pre_pos h₁
  · exact p.m.pre_pos h₂
  · exact p.w.pre_pos h₃
  · exact le_rfl

end Box

def left (I : Range) : Range :=
  if I.r = 0 then I else ⟨2 * I.l,I.l + I.r,2 * I.d⟩

def right (I : Range) : Range :=
  if I.r = 0 then I else ⟨I.l + I.r,2 * I.r,2 * I.d⟩

theorem halves {I : Range} {x : ℝ} (h : I.Has x) : (left I).Has x ∨ (right I).Has x := by
  by_cases e : I.r = 0
  · left; rwa [left,if_pos e]
  have hp := h.1
  have hl := h.2.1
  have hr := h.2.2.resolve_left e
  rcases lt_or_ge (2 * I.d * x) (I.l + I.r : ℝ) with hh | hh
  · left
    simp only [left,if_neg e,Range.Has,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    exact ⟨by omega,by linarith,Or.inr hh⟩
  · right
    simp only [right,if_neg e,Range.Has,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    exact ⟨by omega,hh,Or.inr (by linarith)⟩

end SPR.N9.NearTable
end
