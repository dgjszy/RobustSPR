import SPR.N9.Limit.Order

/-!
# The eight simple positive weak roots at full degree with initial cell zero
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

/-- Exact weak degree and initial cell, even when the first position vanishes. -/
def Wide : Prop := u.d.cell 0 = 0 ∧ u.weak.natDegree = 9

theorem wlead (h : u.Wide) (e : Bool) : 0 < (u.P e).coeff 4 := by
  rw [P,axial_coeff]
  have hd := h.2
  exact mul_pos (by norm_num) (u.ref.coeff_pos (by cases e <;> decide)
    (by rw [hd]; cases e <;> decide))

theorem wstart (h : u.Wide) (e : Bool) : 0 < (u.P e).eval 0 := by
  cases e
  · apply lt_of_le_of_ne u.x_nonneg
    intro he
    have hr := u.no_origin h.1
    rw [P,← coeff_zero_eq_eval_zero,axial_coeff] at he
    exact Bool.false_ne_true (hr.symm.trans (u.phase.hasOrigin.mpr (by simpa using he.symm)))
  exact u.c_pos

def w (j : ℕ) : ℝ :=
  if hj : 0 < j ∧ j < u.phase.core.natDegree then
    phaseLevelSquare u.phase.hurwitz j hj.1 hj.2
  else 0

variable {j k : ℕ} (h : u.Wide)

include h

theorem core : u.phase.core.natDegree = 9 := by
  simpa [u.no_origin h.1,h.2] using u.phase.core_degree

theorem wp (hj : 1 ≤ j) (hu : j ≤ 8) : 0 < u.w j := by
  rw [w,dif_pos (by rw [u.core h]; omega)]
  exact phaseLevelSquare_pos ..

local notation "quarter" => (Real.pi / 2)

theorem wa (hj : 1 ≤ j) (hu : j ≤ 8) :
    u.phase.angle (Real.sqrt (u.w j)) = j * quarter := by
  rw [w,dif_pos (by rw [u.core h]; omega),ReferencePhase.angle,u.no_origin h.1,
    if_neg Bool.false_ne_true,add_zero,phaseLevelSquare_phase]

theorem wm (hj : 1 ≤ j) (hm : j < k) (hu : k ≤ 8) : u.w j < u.w k := by
  apply (Real.sqrt_lt_sqrt_iff (u.wp h hj (by omega)).le).mp
  apply (u.phase.angle_strictMono u.ref.min_degree).lt_iff_lt.mp
  rw [u.wa h hj (by omega),u.wa h (by omega) hu]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm) Real.pi_div_two_pos

theorem left (i : Fin 10) (hj : 1 ≤ j) (hl : j ≤ u.d.cell i) : u.w j < u.t i := by
  have hi : 0 < u.t i := lt_of_le_of_ne (u.nonneg i) (by
    intro hz; have := (u.at_zero i hz.symm).2; omega)
  have hh := u.idx_lt i
  rw [u.preserved,h.2] at hh
  apply (Real.sqrt_lt_sqrt_iff (u.wp h hj (by omega)).le).mp
  apply (u.phase.angle_strictMono u.ref.min_degree).lt_iff_lt.mp
  rw [u.wa h hj (by omega)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) Real.pi_div_two_pos.le).trans_lt
    (u.chamber hi).1

theorem right (i : Fin 10) (hl : u.d.cell i < j) (hu : j ≤ 8) : u.t i < u.w j := by
  rcases (u.nonneg i).eq_or_lt with hz|hi
  · exact hz.symm.trans_lt (u.wp h (by omega) hu)
  apply (Real.sqrt_lt_sqrt_iff hi.le).mp
  apply (u.phase.angle_strictMono u.ref.min_degree).lt_iff_lt.mp
  rw [u.wa h (by omega) hu]
  exact (u.chamber hi).2.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt hl) Real.pi_div_two_pos.le)

theorem wzero (e : Bool) (i : Fin 4) : (u.P e).eval (u.w (level e i)) = 0 := by
  have hp := u.wp h (j := level e i) (by unfold level; omega)
    (by cases e <;> unfold level <;> simp <;> omega)
  have ha := u.wa h (j := level e i) (by unfold level; omega)
    (by cases e <;> unfold level <;> simp <;> omega)
  obtain ⟨he,ho⟩ := axis_values_of_phase (Real.sqrt_pos.mpr hp) (u.phase.value _)
  rw [Real.sq_sqrt hp.le] at he ho
  cases e
  · have heq : u.phase.angle (Real.sqrt (u.w (level false i))) = i.val * Real.pi + quarter := by
      rw [ha]
      simp only [level,Bool.toNat_false,add_zero]
      push_cast
      ring
    rw [heq,Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi] at he
    simpa [P,axial] using he
  have heq : u.phase.angle (Real.sqrt (u.w (level true i))) =
      ((i.val + 1 : ℕ) : ℝ) * Real.pi := by
    rw [ha]
    simp only [level,Bool.toNat_true]
    push_cast
    ring
  rw [heq,Real.sin_nat_mul_pi] at ho
  simpa [P,axial] using ho

end Run
end
end SPR.N9.Limit

