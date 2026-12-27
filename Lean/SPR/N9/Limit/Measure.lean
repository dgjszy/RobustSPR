import SPR.N9.Limit.Order

/-!
# Ordinary coefficient widths and the retained leading terms
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem shift_ge (K : Box 9) {c : ℝ} (hc : 0 ≤ c) (e : Bool) (k : ℕ) :
    (width K e).coeff k ≤ (taylor c (width K e)).coeff k := by
  rw [taylor_coeff,eval_eq_sum_range]
  have h (j : ℕ) (_ : j ∈ Finset.range ((hasseDeriv k (width K e)).natDegree + 1)) :
      0 ≤ (hasseDeriv k (width K e)).coeff j * c ^ j := by
    rw [hasseDeriv_coeff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (width_nonneg K e _)) (pow_nonneg hc _)
  have hu := Finset.single_le_sum h (Finset.mem_range.mpr (Nat.succ_pos _))
  simpa [hasseDeriv_coeff] using hu

namespace Run

variable (u : Run K b)

abbrev W (e : Bool) := u.A e true - u.A e false

theorem same_width (e : Bool) : width u.B e = u.W e := by rw [width,u.edge_eq,u.edge_eq]

theorem nonnegative (e : Bool) (k : ℕ) : 0 ≤ (u.W e).coeff k := by
  rw [← u.same_width]
  exact width_nonneg _ _ _

theorem positive_width (hw : ∀ j, K.lower j < K.upper j) (e : Bool) (k : ℕ)
    (hk : 2 * k + e.toNat < 9) : 0 < (u.W e).coeff k := by
  have hh : 0 < (width K e).coeff k := by
    rw [width_coeff,dif_pos hk]
    exact sub_pos.mpr (hw _)
  rw [W,A,A,upper_end,lower_end,add_sub_cancel_left,coeff_C_mul]
  apply mul_pos _ (hh.trans_le (shift_ge _ u.ap.le _ _))
  split
  · exact one_pos
  exact u.retained

theorem odd_monic (v : Bool) : (u.A true v).coeff 4 = 1 := by
  rw [← u.edge_eq,top_odd]

theorem lead (e v : Bool) : 0 < (u.A e v).coeff 4 := by
  cases v
  · rw [A,lower_end,quartic u.base.stable]
    exact edge_lead u.base.stable _ _
  apply lt_of_lt_of_le _ (end_order K u.ap.le u.hr.1 e _)
  rw [lower_end,quartic u.base.stable]
  exact edge_lead u.base.stable _ _

theorem G_top : 0 < u.G.coeff 3 := by
  have h := u.lead false false
  rw [u.fact,coeff_X_mul] at h
  exact h

theorem width_deg (e : Bool) : (u.W e).natDegree ≤ if e then 3 else 4 := by
  rw [← u.same_width]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [width_coeff,dif_neg]
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_false,
    Bool.toNat_true] at * <;> omega

end Run
end
end SPR.N9.Limit

