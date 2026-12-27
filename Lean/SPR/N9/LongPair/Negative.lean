import SPR.N9.LongPair.Lead

/-!
# The additional root left of the origin
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open Filter Set SPR.General.Loss SPR.General.RadiusBound

theorem hp : 0 < C.hi := C.R.ref.coeff_pos (by decide) (by rw [C.degree]; decide)
theorem lop : 0 < C.lo := C.R.positive_top C.ht

theorem positive : 0 < C.Lp.eval 0 := by
  have h (e u : Bool) := edge_zero C.R.ref.stable e u
  have hp (u : Bool) : 0 < (C.sheet u u).eval 0 := by
    simp only [sheet,face,block,Bool.false_eq_true,Bool.not_false,if_false,if_true,
      eval_add,eval_mul,eval_X,zero_mul,add_zero,← coeff_zero_eq_eval_zero (p := evenAxis C.num),
      coeff_evenAxis,pow_zero,one_mul]
    exact mul_pos (C.R.positive_zero C.hz) (h _ _)
  have hj : 0 < C.J.eval 0 := by
    have ha := C.origin.trans C.αρ
    have hv := ha.trans (C.ρη.trans (C.ηξ.trans C.ξv))
    have hq := hv.trans (C.vf.trans C.fq₀)
    have he : 0 < (C.F true*C.H true).eval 0 := by
      rw [eval_mul]; exact mul_pos (h _ _) (h _ _)
    rw [C.old_value] at he
    have hm := pos_of_mul_pos_right he (mul_pos_of_neg_of_neg
      (sub_neg.mpr ha) (sub_neg.mpr (hq.trans C.qW))).le
    rw [C.new_value]
    exact mul_pos (mul_pos C.move.pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr (ha.trans_le C.start_bounds.1)) (sub_neg.mpr (hq.trans C.move.pw)))) hm
  rw [C.cross,eval_add,eval_mul,eval_mul,eval_mul]
  exact add_pos (mul_pos (mul_pos (h _ _) (h _ _)) (hp _)) (mul_pos hj (hp _))

theorem top : 0 < C.Lp.coeff 17 := by
  have ht : 0 < C.J.coeff 8 := by
    rw [J,Coupled.top]
    exact mul_pos C.move.pos C.weight_pos
  have hm : 0 < (C.F false*C.H false).coeff 8 := by
    rw [show 8 = 4+4 from rfl,F,H,coeff_mul_add_eq_of_natDegree_le
      (edge_degree C.R.ref.stable _ _).le (edge_degree C.R.ref.stable _ _).le]
    exact mul_pos (C.edge_pos₄ _ _) (C.edge_pos₄ _ _)
  rw [C.cross,coeff_add,show 17 = 8+9 from rfl,coeff_mul_add_eq_of_natDegree_le
    C.square_bound (C.sheet_bound true),coeff_mul_add_eq_of_natDegree_le
    C.j_bound (C.sheet_bound false)]
  exact add_pos (mul_pos hm (C.sheet_rise _)) (mul_pos ht (C.sheet_rise _))

private theorem negative {R : ℝ[X]} (hp0 : 0 < R.coeff 17) (hd : R.natDegree = 17)
    (h₀ : 0 < R.eval 0) : ∃ r : ℝ, r < 0 ∧ R.IsRoot r := by
  let P := R.comp (-X)
  have hp : P.natDegree = 17 := by simp [P, natDegree_comp, hd]
  have hl : P.leadingCoeff = -(R.coeff 17) := by
    dsimp only [P]
    rw [leadingCoeff_comp (by simp), leadingCoeff, hd]
    norm_num
  have hol := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide)) (hl.trans_le (neg_nonpos.mpr hp0.le))
  obtain ⟨x, hx, hPx⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hol.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  have hneg : R.eval (-x) < 0 := by simpa [P, eval_comp] using hPx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (neg_nonpos.mpr hx.le) R.continuous.continuousOn
    (show 0 ∈ Icc (R.eval (-x)) (R.eval 0) from ⟨hneg.le, h₀.le⟩)
  exact ⟨r,hr.2.lt_of_ne (by intro e; rw [e] at he; exact h₀.ne' he),he⟩

theorem leftRoot : ∃ r : ℝ, r < 0 ∧ C.Lp.IsRoot r :=
  negative C.top (C.bound.antisymm (le_natDegree_of_ne_zero C.top.ne')) C.positive

end Chart

end
end SPR.N9.LongPair
