import SPR.N9.Short.Reverse
import SPR.N9.Shift.Reverse
import SPR.N9.Shift.Origin
import SPR.N9.Words.Stage

/-!
# Both physical single-end charts with one common orientation

A packet is built from a single realization. It can be read at
any internal cell without another choice of coordinate or width.
-/

namespace SPR.N9.Short

open Polynomial SPR.General

structure Packet (d : Pattern) (rev : Bool) where
  D : Data
  valid : D.Valid
  read : ∀ (r : ℕ) (up : Bool), 1 ≤ r → r ≤ 7 →
    d.marked (if rev then 8 - r else r) (if rev then !up else up) → Nonempty (Pin D r up)

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

private theorem total (r : ℕ) (up : Bool) (hl : 1 ≤ r) (hr : r ≤ 7) :
    (if !up then 8-r+1 else 8-r-1) + (if up then r+1 else r-1) = 8 := by
  cases up <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
    <;> omega

include R in
theorem at_origin (hz : d.chart.zero) (ht : d.chart.top = false) :
    Nonempty (Packet d true) := by
  obtain ⟨f,h⟩ := Shift.cancel R hz ht
  refine ⟨⟨_,Data.flip_valid h.valid,?_⟩⟩
  intro r up hl hr hh
  obtain ⟨a⟩ := R.marked hh
  exact ⟨Pin.reverse h.valid hr hl (total r up hl hr) (h.pin a)⟩

include R in
theorem at_top (hz : d.chart.zero = false) (ht : d.chart.top) :
    Nonempty (Packet d false) := by
  have h := Shift.invert_valid R hz ht
  refine ⟨⟨_,Data.flip_valid h,?_⟩⟩
  intro r up hl hr hh
  obtain ⟨a⟩ := R.marked hh
  refine ⟨Pin.reverse h hr hl (total r up hl hr)
    (Shift.reverse hz ht (by omega) (by omega) ?_)⟩
  rw [show 8-(8-r) = r by omega,Bool.not_not]
  exact a

theorem Packet.pair {rev : Bool} (P : Packet d rev) (r : ℕ) (hl : 1 ≤ r) (hr : r ≤ 7)
    (hh : d.twice (if rev then 8 - r else r)) :
    Nonempty (Pin P.D r false) ∧ Nonempty (Pin P.D r true) := by
  cases rev
  · exact ⟨P.read r false hl hr (Bool.and_eq_true_iff.mp hh).1,
      P.read r true hl hr (Bool.and_eq_true_iff.mp hh).2⟩
  exact ⟨P.read r false hl hr (Bool.and_eq_true_iff.mp hh).2,
    P.read r true hl hr (Bool.and_eq_true_iff.mp hh).1⟩

end SPR.N9.Short

