import SPR.N9.Bands.Slot

/-!
# Directed crossings of the eight bands

A positive row in cell `m - 1` and a negative row in cell `m` are the
two directions at level `m`. Their selected corners differ only in the
parity of that level. The predicates here use the actual live slots, with
neither endpoint contributing a hit.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

namespace Bands

/-- A front hit has positive height and approaches from cell `m - 1`. -/
def target (odd : Bool) (k : Fin 4) (front : Bool) : ℕ :=
  level odd k - front.toNat

/-- The moving channel picks the early root on a front hit. -/
def moving (k : Fin 4) (front : Bool) : Bool := if front then early k else !early k

/-- The opposite channel is unchanged in the two directions. -/
def fixed (odd : Bool) (k : Fin 4) : Bool := odd != early k

theorem target_choice (odd : Bool) (k : Fin 4) (front : Bool) :
    choice odd (target odd k front) = moving k front ∧
    choice (!odd) (target odd k front) = fixed odd k := by
  cases odd <;> fin_cases k <;> cases front <;> decide

theorem target_sym (odd : Bool) (k : Fin 4) (front : Bool) :
    (choice false (target odd k front) != choice true (target odd k front)) =
      (odd == front) := by
  cases odd <;> fin_cases k <;> cases front <;> decide

end Bands

namespace Pattern

variable (d : Pattern)

def hit (odd : Bool) (k : Fin 4) (front : Bool) : Bool :=
  (List.range 10).any fun i ↦
    d.chart.live i && (d.chart.up i == front) && (d.cell i == target odd k front)

def reversal (odd : Bool) (k : Fin 4) : Bool := d.hit odd k true && d.hit odd k false

/-- A side comparison sees the two directions together on its own parity. -/
def extraBand (odd v : Bool) (k : Fin 4) : Bool :=
  (fixed odd k == v) && d.reversal odd k

/-- In a gap only the direction selecting the fixed opposite side is read. -/
def extraGap (odd v : Bool) (k : Fin 4) : Bool :=
  d.hit (!odd) k (early k == v)

theorem of_hit {odd front : Bool} {k : Fin 4} (hh : d.hit odd k front) :
    ∃ i : Fin 10, d.chart.live i ∧ d.chart.up i = front ∧ d.cell i = target odd k front := by
  obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp hh
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hm
  exact ⟨⟨i,List.mem_range.mp hi⟩,hm.1.1,hm.1.2,hm.2⟩

end Pattern

namespace Realization

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

include R in
theorem bounds (i : Fin 10) :
    d.chart.base i ≤ d.cell i ∧ d.cell i ≤ d.chart.base i + d.chart.allowance := by
  rw [← R.slots]
  exact (R.mode.ordered R.ref R.phase).bounds i

include R in
theorem low_hit {front : Bool} (hh : d.hit false 0 front) : d.chart.zero = false := by
  obtain ⟨i,hi,hu,he⟩ := d.of_hit hh
  by_contra hz
  have hz' : d.chart.zero = true := Bool.eq_true_of_not_eq_false hz
  have hc : d.chart ≠ .positive := by intro h; rw [h] at hz'; contradiction
  have hp : i.val ≠ 0 := by
    have hl := R.mode.left.mp hz'
    exact fun h ↦ ((R.inside hi).1.ne' ((congrArg R.support.nodes (Fin.ext h)).trans hl))
  have hm := (R.bounds i).1
  rw [Chart.base,if_neg hc,he] at hm
  have hj : i.val = 1 := by
    cases front <;> norm_num [target,level] at hm
    omega
  have hu' : d.chart.up i = true := by simp [Chart.up,hc,hj]
  rw [← hu,hu'] at hm
  norm_num [target,level,hj] at hm

include R in
theorem high_hit {front : Bool} (hh : d.hit true 3 front) : d.chart.top = false := by
  obtain ⟨i,hi,hu,he⟩ := d.of_hit hh
  by_contra hz
  have hz' : d.chart.top = true := Bool.eq_true_of_not_eq_false hz
  have hc : d.chart ≠ .positive := by intro h; rw [h] at hz'; contradiction
  have hp : i.val ≠ 9 := by
    have hl := R.mode.right.mp hz'
    exact fun h ↦ ((R.inside hi).2.ne ((congrArg R.support.nodes (Fin.ext h)).trans hl))
  have hm := (R.bounds i).2
  rw [Chart.base,Chart.allowance,if_neg hc,if_neg hc,he] at hm
  have hj : i.val = 8 := by cases front <;> norm_num [target,level] at hm <;> omega
  have hu' : d.chart.up i = false := by simp [Chart.up,hc,hj]
  rw [← hu,hu'] at hm
  norm_num [target,level,hj] at hm

end Realization
end SPR.N9

