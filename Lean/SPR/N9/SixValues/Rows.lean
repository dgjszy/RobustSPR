import SPR.N9.SixValues.Physical

/-!
# A common set of eight rows of the four one-ended words

The fourth row may belong to cell 3 or to cell 4. In the latter case the
fourth and fifth rows are on different sides of a true root. The ninth row
is always on the high side of cell 7.
-/
namespace SPR.N9.SixValues
noncomputable section
open Shift Polynomial

/-- The numbering skips one additional contact in cell 5 or 7. -/
structure Rows (D : Data) where
  ok : D.Valid
  pos : 0 < (D.P false).coeff 3
  first : Pin D 1 true
  second : Pin D 2 false
  third : Pin D 2 true
  cell : ℕ
  branch : cell = 3 ∨ cell = 4
  fourth : Pin D cell false
  fifth : Pin D 4 true
  sixth : Pin D 5 false
  middle : Pin D 6 false ⊕ Pin D 6 true
  last : Pin D 7 true

namespace Rows
variable {D : Data} (R : Rows D)

def τ := read R.first
def a := read R.second
def b := read R.third
def w := read R.fourth
def v := read R.fifth
def x := read R.sixth
def m := Sum.elim (fun z => read z) (fun z => read z) R.middle
def q := read R.last

theorem τa : R.τ.t < R.a.t := prior R.first R.second (by decide) (by decide) (by decide)
theorem ab : R.a.t < R.b.t :=
  (R.second.before true true 0 (by decide) (by decide)).trans
    (R.third.after true true 0 (by decide) (by decide))

theorem bw : R.b.t < R.w.t := by
  have h := R.branch
  exact prior R.third R.fourth (by decide) (by omega) (by omega)

theorem wv : R.w.t < R.v.t := by
  rcases R.branch with h | h
  · exact prior R.fourth R.fifth (by omega) (by decide) (by omega)
  exact (R.fourth.before false false 2 (by rw [h]; decide) (by rw [h]; decide)).trans
    (R.fifth.after false false 2 (by decide) (by decide))

theorem vx : R.v.t < R.x.t := prior R.fifth R.sixth (by decide) (by decide) (by decide)

theorem xm : R.x.t < R.m.t := by
  unfold m
  cases R.middle with
  | inl p => exact prior R.sixth p (by decide) (by decide) (by decide)
  | inr p => exact prior R.sixth p (by decide) (by decide) (by decide)

theorem mq : R.m.t < R.q.t := by
  unfold m
  cases R.middle with
  | inl p => exact prior p R.last (by decide) (by decide) (by decide)
  | inr p => exact prior p R.last (by decide) (by decide) (by decide)

abbrev C := frame R.ok

def Outside (p : Point) := R.C.Reads (gain D) p ∧ 0 < R.C.Q p.t
def Inside (p : Point) := R.C.Reads (gain D) p ∧ R.C.Q p.t < 0

theorem first_ok : R.Outside R.τ :=
  ⟨original R.ok R.pos R.first,beforePole R.ok R.first (by decide)⟩
theorem second_ok : R.Outside R.a :=
  ⟨original R.ok R.pos R.second,beforePole R.ok R.second (by decide)⟩
theorem third_ok : R.Outside R.b :=
  ⟨original R.ok R.pos R.third,beforePole R.ok R.third (by decide)⟩
theorem fourth_ok : R.Inside R.w := by
  have h := R.branch
  exact ⟨original R.ok R.pos R.fourth,betweenPoles R.ok R.fourth (by omega) (by omega)⟩
theorem fifth_ok : R.Inside R.v :=
  ⟨original R.ok R.pos R.fifth,betweenPoles R.ok R.fifth (by decide) (by decide)⟩
theorem sixth_ok : R.Outside R.x :=
  ⟨original R.ok R.pos R.sixth,afterPole R.ok R.sixth (by decide)⟩
theorem mid_ok : R.Outside R.m := by
  unfold m
  cases R.middle with
  | inl p => exact ⟨original R.ok R.pos p,afterPole R.ok p (by decide)⟩
  | inr p => exact ⟨original R.ok R.pos p,afterPole R.ok p (by decide)⟩
theorem last_ok : R.Outside R.q :=
  ⟨original R.ok R.pos R.last,afterPole R.ok R.last (by decide)⟩

end Rows
end
end SPR.N9.SixValues
