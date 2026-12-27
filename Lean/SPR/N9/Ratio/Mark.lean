import SPR.N9.Words.Necessary

/-!
# Reading actual slots by cell number and direction

A mark carries its original slot. In one cell the negative mark
necessarily precedes the positive mark, even in the charts with pads.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

namespace Pattern

def marked (d : Pattern) (r : ℕ) (up : Bool) : Bool :=
  (List.range 10).any fun i ↦
    d.chart.live i && (d.chart.up i == up) && (d.cell i == r)

def twice (d : Pattern) (r : ℕ) : Bool := d.marked r false && d.marked r true

end Pattern

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r s : ℕ} {p q : Bool}

/-- An original, unpadded slot of the same physical realization. -/
structure Mark (R : Realization K b d) (r : ℕ) (up : Bool) where
  i : Fin 10
  live : d.chart.live i
  dir : d.chart.up i = up
  cell : d.cell i = r

namespace Realization

theorem marked (R : Realization K b d) (h : d.marked r p) : Nonempty (Mark R r p) := by
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at he
  exact ⟨⟨⟨i,List.mem_range.mp hi⟩,he.1.1,he.1.2,he.2⟩⟩

theorem twice (R : Realization K b d) (h : d.twice r) :
    Nonempty (Mark R r false) ∧ Nonempty (Mark R r true) :=
  ⟨R.marked (Bool.and_eq_true_iff.mp h).1,R.marked (Bool.and_eq_true_iff.mp h).2⟩

end Realization

namespace Mark

variable (a : Mark R r p)

/-- Positive squared frequency of this marked row. -/
noncomputable def x : ℝ := R.t a.i

theorem pos : 0 < a.x := R.pos a.live

theorem lt (z : Mark R s q) (h : r < s) : a.x < z.x := by
  apply R.order a.live z.live
  by_contra! he
  have hm := (R.mode.ordered R.ref R.phase).mono he
  rw [R.slots,R.slots,a.cell,z.cell] at hm
  exact h.not_ge hm

theorem pair (l : Mark R r false) (u : Mark R r true) : l.x < u.x := by
  apply R.order l.live u.live
  by_contra! he
  rcases he.eq_or_lt with he | he
  · have hu := u.dir
    rw [he,l.dir] at hu
    contradiction
  let j : Fin 10 := ⟨u.i.val + 1,lt_of_le_of_lt (Nat.succ_le_of_lt he) l.i.isLt⟩
  have ho := R.mode.ordered R.ref R.phase
  have hm := (ho.step u.i j rfl u.dir).trans_le (ho.mono (Nat.succ_le_of_lt he : j ≤ l.i))
  rw [R.slots,R.slots,l.cell,u.cell] at hm
  exact (lt_irrefl _ hm)

theorem source : d.source a.i = (if p then r + 1 else r - 1) := by
  rw [Pattern.source,a.cell,a.dir]

theorem before (odd u : Bool) (k : Fin 4) (hu : choice odd r = u)
    (h : (if p then r + 1 else r - 1) < level odd k) :
    a.x < root R.ref.stable odd u k := by
  have he := R.before a.live odd k (by rw [a.source]; exact h)
  rw [a.cell,hu] at he
  exact he

theorem after (odd u : Bool) (k : Fin 4) (hu : choice odd r = u)
    (h : level odd k ≤ (if p then r + 1 else r - 1)) :
    root R.ref.stable odd u k < a.x := by
  have he := R.after a.live odd k (by rw [a.source]; exact h)
  rw [a.cell,hu] at he
  exact he

theorem sign (odd : Bool) :
    Signed (!(choice odd r)) ((block b odd).eval a.x) := by
  simpa only [a.cell] using! R.block_sign a.live odd

theorem ne (odd u : Bool) (hu : choice odd r = u) :
    (edge K odd u).eval a.x ≠ 0 := by
  simpa only [a.cell,hu] using! R.axis_ne a.live odd

theorem zero (u v : Bool) (hu : choice false r = u) (hv : choice true r = v) :
    (face K b false u v).eval a.x = 0 := by
  simpa only [a.cell,hu,hv,Bool.not_false] using! R.face_zero a.live false

end Mark
end SPR.N9

