import SPR.N9.Limit.Distinct

/-!
# Physical weak phase cells of a limiting reference
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

def phase : ReferencePhase u.weak := Classical.choice u.ref.phase

def idx (i : Fin 10) : ℕ :=
  if u.t i = 0 then 0 else phaseCell (u.phase.angle (Real.sqrt (u.t i)))

theorem actual {i : Fin 10} (hi : 0 < u.t i) :
    InPhaseCell (u.idx i) (u.phase.angle (Real.sqrt (u.t i))) := by
  have hw := Real.sqrt_pos.mpr hi
  have ha := (u.phase.angle_bounds u.ref.min_degree hw).1
  obtain ⟨he,ho⟩ := axis_values_of_phase hw (u.phase.value _)
  rw [Real.sq_sqrt hi.le] at he ho
  have hE : (evenAxis u.weak).eval (u.t i) ≠ 0 := u.X_ne i
  have hO : (oddAxis u.weak).eval (u.t i) ≠ 0 := u.C_ne i
  rw [he] at hE
  rw [ho] at hO
  rw [idx,if_neg hi.ne']
  exact phaseCell_spec ((mul_nonneg (Nat.cast_nonneg _) Real.pi_div_two_pos.le).trans ha.le)
    (right_ne_zero_of_mul hE) (right_ne_zero_of_mul hO)

theorem idx_lt (i : Fin 10) : u.idx i < u.weak.natDegree := by
  rcases (u.nonneg i).eq_or_lt with hz|hp
  · rw [idx,if_pos hz.symm]
    have := u.ref.min_degree
    omega
  exact (u.actual hp).index_lt (u.phase.angle_bounds u.ref.min_degree (Real.sqrt_pos.mpr hp)).2.le

theorem idx_mono : Monotone u.idx := by
  intro i j hij
  rcases (u.nonneg i).eq_or_lt with hz|hp
  · rw [idx,if_pos hz.symm]
    exact Nat.zero_le _
  have h := u.mono hij
  exact (u.actual hp).index_mono (u.actual (hp.trans_le h))
    ((u.phase.angle_strictMono u.ref.min_degree).monotone (Real.sqrt_le_sqrt h))

private theorem negative {x m y : ℝ} {p : Bool} (h : Signed (!p) x) (he : x = m * y)
    (hm : 0 < m) : decide (y < 0) = p := by
  rw [he] at h
  cases p
  · have : 0 < y := pos_of_mul_pos_right h hm.le
    exact decide_eq_false this.not_gt
  exact decide_eq_true (neg_of_mul_neg_right h hm.le)

theorem axes (i : Fin 10) :
    choice false (u.idx i) = u.ec i ∧ choice true (u.idx i) = u.oc i := by
  rcases (u.nonneg i).eq_or_lt with hz|hp
  · have hi := u.initial_zero i hz.symm
    subst i
    have he := u.X_sign 0
    have ho := u.C_sign 0
    rw [X₀,← hz] at he
    rw [C₀,← hz] at ho
    rw [idx,if_pos hz.symm]
    have a := sign_unique he (show Signed true _ from u.x_first hz.symm)
    have b := sign_unique ho (show Signed true _ from u.c_pos)
    change false = u.ec 0 ∧ false = u.oc 0
    simpa using And.intro a.symm b.symm
  have hw := Real.sqrt_pos.mpr hp
  obtain ⟨he,ho⟩ := axis_values_of_phase hw (u.phase.value _)
  rw [Real.sq_sqrt hp.le] at he ho
  have hm := u.phase.amplitude_pos hw
  obtain ⟨hE,hO⟩ := (u.actual hp).trig_signs
  exact ⟨hE.symm.trans (negative (u.X_sign i) he hm),
    hO.symm.trans (negative (u.C_sign i) ho (div_pos hm hw))⟩

private theorem residue {i j : ℕ} (h : choice false i = choice false j ∧
    choice true i = choice true j) : i % 4 = j % 4 := by
  have hi : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj : j % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold choice quadrantEvenNegative quadrantOddNegative at h
  generalize i % 4 = a, j % 4 = c at *
  interval_cases a <;> interval_cases c <;> revert h <;> decide

theorem mod_four (i : Fin 10) : u.idx i % 4 = u.d.cell i % 4 := residue (u.axes i)

end Run
end
end SPR.N9.Limit

