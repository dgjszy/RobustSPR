import SPR.N9.Ratio.Mark

/-!
# Squared frequencies of all weak phase levels

Level one is allowed to equal zero when the weak constant term vanishes.
Level eight is used only with a nonvanishing top coefficient.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

noncomputable section

namespace Realization

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

local notation "quarter" => (Real.pi / 2)

/-- The reference event at phase level k. The fallback is used at a
missing endpoint. Every use of its phase requires a valid level. -/
def w (k : ℕ) : ℝ :=
  let m := k - R.phase.origin.toNat
  if h : 0 < m ∧ m < R.phase.core.natDegree then
    phaseLevelSquare R.phase.hurwitz m h.1 h.2
  else 0

theorem w_nonneg (k : ℕ) : 0 ≤ R.w k := by
  unfold w
  dsimp only
  split
  · exact (phaseLevelSquare_pos ..).le
  exact le_rfl

theorem core_size : R.phase.core.natDegree + R.phase.origin.toNat = b.natDegree := by
  have h := R.phase.core_degree
  cases he : R.phase.origin <;> simpa [he] using h

include R in
theorem degree8 : 8 ≤ b.natDegree := by
  have h := R.ref.lead.2
  omega

include R in
theorem degree9 (ht : d.chart.top = false) : b.natDegree = 9 :=
  R.ref.degree.antisymm (le_natDegree_of_ne_zero (R.positive_top ht).ne')

theorem w_phase {k : ℕ} (hk : 0 < k) (hn : k < b.natDegree) :
    R.phase.angle (Real.sqrt (R.w k)) = (k : ℝ) * quarter := by
  have h := R.core_size
  have hs : R.phase.origin.toNat ≤ 1 := by cases R.phase.origin <;> decide
  have hl : k - R.phase.origin.toNat < R.phase.core.natDegree := by omega
  unfold w ReferencePhase.angle
  dsimp only
  split
  · rw [phaseLevelSquare_phase,Nat.cast_sub (by omega)]
    cases R.phase.origin <;> simp
    ring
  · next hne =>
    have he : k = R.phase.origin.toNat := by omega
    rw [he,Real.sqrt_zero,rootPhase_zero]
    cases R.phase.origin <;> simp

theorem w_pos {k : ℕ} (hk : R.phase.origin.toNat < k) (hn : k < b.natDegree) :
    0 < R.w k := by
  have h := R.core_size
  unfold w
  dsimp only
  rw [dif_pos (by omega)]
  exact phaseLevelSquare_pos ..

theorem first_pos (hz : d.chart.zero = false) : 0 < R.w 1 := by
  have he : R.phase.origin = false := by
    apply Bool.eq_false_iff.mpr
    exact fun ht ↦ Bool.false_ne_true (hz.symm.trans
      (R.missing_zero.mpr (R.phase.hasOrigin.mp ht)))
  apply w_pos
  · rw [he]; decide
  exact lt_of_lt_of_le (by decide) R.degree8

theorem w_lt {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < b.natDegree) :
    R.w i < R.w j := by
  apply (Real.sqrt_lt_sqrt_iff (R.w_nonneg i)).mp
  apply (R.phase.angle_strictMono R.ref.min_degree).lt_iff_lt.mp
  rw [R.w_phase hi (hij.trans hj),R.w_phase (hi.trans hij) hj]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_div_two_pos

theorem w_even (i : ℕ) (hi : 2 * i + 1 < b.natDegree) :
    (evenAxis b).eval (R.w (2 * i + 1)) = 0 := by
  rcases (R.w_nonneg (2 * i + 1)).eq_or_lt with he | hp
  · have ha := R.w_phase (by omega) hi
    rw [← he,Real.sqrt_zero,ReferencePhase.angle,rootPhase_zero] at ha
    have ho : R.phase.origin = true := by
      by_contra! hno
      rw [if_neg hno,zero_add] at ha
      exact (mul_pos (by positivity) Real.pi_div_two_pos).ne ha
    rw [← he,← coeff_zero_eq_eval_zero,coeff_evenAxis]
    simpa using R.phase.hasOrigin.mp ho
  have he := (axis_values_of_phase (Real.sqrt_pos.mpr hp) (R.phase.value _)).1
  have hv : R.phase.angle (Real.sqrt (R.w (2 * i + 1))) = i * Real.pi + quarter := by
    rw [R.w_phase (by omega) hi]
    push_cast
    ring
  rw [Real.sq_sqrt hp.le,hv,Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi] at he
  simpa using he

theorem w_odd (i : ℕ) (hi : 2 * (i + 1) < b.natDegree) :
    (oddAxis b).eval (R.w (2 * (i + 1))) = 0 := by
  have hp := R.w_pos (by cases R.phase.origin <;> simp; omega) hi
  have he := (axis_values_of_phase (Real.sqrt_pos.mpr hp) (R.phase.value _)).2
  have hv : R.phase.angle (Real.sqrt (R.w (2 * (i + 1)))) = ((i + 1 : ℕ) : ℝ) * Real.pi := by
    rw [R.w_phase (by omega) hi]
    push_cast
    ring
  rw [Real.sq_sqrt hp.le,hv,Real.sin_nat_mul_pi] at he
  simpa using he

end Realization
end
end SPR.N9

