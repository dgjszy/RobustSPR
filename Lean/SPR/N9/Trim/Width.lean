import SPR.N9.Trim.Nest

/-!
# All physical intervals retain positive length along this auxiliary family
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

/-- A positive coefficient stays positive after translation to the left. -/
theorem shifted (hc : 0 ≤ c) (hw : ∀ j, K.lower j < K.upper j) (e : Bool) (k : ℕ)
    (hk : 2 * k + e.toNat < 9) : 0 < (taylor c (width K e)).coeff k := by
  rw [taylor_coeff,eval_eq_sum_range]
  refine Finset.sum_pos' ?_ ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),?_⟩
  · intro j _
    rw [hasseDeriv_coeff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (width_nonneg K e _)) (pow_nonneg hc _)
  simpa [hasseDeriv_coeff,width_coeff,hk] using hw ⟨2*k + e.toNat,hk⟩

theorem translated (hc : 0 ≤ c) (hr : 0 < r) (hw : ∀ j, K.lower j < K.upper j)
    (j : Fin 9) :
    (box K hc hr.le).lower j < (box K hc hr.le).upper j := by
  have hs : 2 * (j.val / 2) + (j.val % 2 == 1).toNat < 9 := by
    cases he : j.val % 2 == 1 <;> simp at he ⊢ <;> omega
  have he : Transport.read K c r j false < Transport.read K c r j true := by
    rw [Transport.read,Transport.read,lower_end,upper_end,coeff_add,coeff_C_mul]
    exact lt_add_of_pos_right _ (mul_pos (by split <;> first | exact hr | exact one_pos)
      (shifted hc hw _ _ hs))
  change endpoint K c r false j < endpoint K c r true j
  unfold endpoint
  split
  · exact he
  exact neg_lt_neg he

end
end SPR.N9.Trim
