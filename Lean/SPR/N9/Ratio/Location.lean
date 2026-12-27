import SPR.N9.Ratio.Weak
import SPR.N9.Ratio.Physical

/-!
# Weak roots, marked frequencies and the opposite true axis

The reference may coincide with an unused root of the same parity.
The opposite true parity is strictly separated because the reference
is nonzero in that component at every true zero.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {i j : ℕ} {r : ℕ} {p : Bool}

local notation "quarter" => (Real.pi / 2)

namespace Mark

variable (a : Mark R r p)

theorem phase : InPhaseCell r (R.phase.angle (Real.sqrt a.x)) := by
  have h := (R.support.row a.i).in_cell R.phase R.ref (R.inside a.live)
  rw [R.index a.live,a.cell] at h
  rw [x,Realization.t,Real.sqrt_sq ((R.support.row _).physical_data (R.inside a.live)).1.le]
  exact h

include a in
theorem degree : r < b.natDegree := by
  have h := ((R.support.row a.i).cell_range R.phase R.ref (R.inside a.live)).2
  rwa [R.index a.live,a.cell] at h

theorem left (i : ℕ) (hi : 0 < i) (hj : i ≤ r) : R.w i < a.x := by
  apply (Real.sqrt_lt_sqrt_iff (R.w_nonneg i)).mp
  apply (R.phase.angle_strictMono R.ref.min_degree).lt_iff_lt.mp
  rw [R.w_phase hi (hj.trans_lt a.degree)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) Real.pi_div_two_pos.le).trans_lt
    a.phase.1

theorem right (j : ℕ) (hi : r < j) (hj : j < b.natDegree) : a.x < R.w j := by
  apply (Real.sqrt_lt_sqrt_iff a.pos.le).mp
  apply (R.phase.angle_strictMono R.ref.min_degree).lt_iff_lt.mp
  rw [R.w_phase (Nat.zero_le _ |>.trans_lt hi) hj]
  exact a.phase.2.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt hi) Real.pi_div_two_pos.le)

end Mark

namespace Realization

variable (R)

theorem gap_at_edge (odd u : Bool) (k : Fin 4) :
    (level odd k : ℝ) * quarter -
      R.phase.angle (Real.sqrt (root R.ref.stable odd u k)) ∈ Set.Icc (-quarter) quarter := by
  have ha := corner_mem K u u
  have hh := R.phase.gap_mem ha.1 (R.ref.stable _ ha) (R.ref.weak _ ha)
    (Real.sqrt_nonneg (root R.ref.stable odd u k))
  have he := phase_root R.ref.stable odd u u k
  rw [ite_self] at he
  rwa [he] at hh

theorem w_except (odd u : Bool) (k : Fin 4)
    (hz : (block b (!odd)).eval (R.w j) = 0) :
    R.w j ≠ root R.ref.stable odd u k := by
  intro h
  rw [h] at hz
  exact (left_ne_zero_of_mul (cross_pos R.ref odd u false k).ne') hz

theorem weak_before (odd u : Bool) (k : Fin 4) (hj : 0 < j)
    (hn : j < b.natDegree) (hl : j < level odd k)
    (hz : (block b (!odd)).eval (R.w j) = 0) :
    R.w j < root R.ref.stable odd u k := by
  refine lt_of_le_of_ne ?_ (R.w_except odd u k hz)
  apply (Real.sqrt_le_sqrt_iff (root_pos _ _ _ _).le).mp
  apply (R.phase.angle_strictMono R.ref.min_degree).le_iff_le.mp
  rw [R.w_phase hj hn]
  have he : ((j : ℝ) + 1) * quarter ≤ (level odd k : ℝ) * quarter :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hl) Real.pi_div_two_pos.le
  linarith only [he,(R.gap_at_edge odd u k).2]

theorem weak_after (odd u : Bool) (k : Fin 4) (hl : level odd k < j)
    (hn : j < b.natDegree) (hz : (block b (!odd)).eval (R.w j) = 0) :
    root R.ref.stable odd u k < R.w j := by
  refine lt_of_le_of_ne ?_ (R.w_except odd u k hz).symm
  apply (Real.sqrt_le_sqrt_iff (R.w_nonneg j)).mp
  apply (R.phase.angle_strictMono R.ref.min_degree).le_iff_le.mp
  rw [R.w_phase (Nat.zero_le _ |>.trans_lt hl) hn]
  have he : ((level odd k : ℝ) + 1) * quarter ≤ (j : ℝ) * quarter :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hl) Real.pi_div_two_pos.le
  linarith only [he,(R.gap_at_edge odd u k).1]

end Realization
end SPR.N9

