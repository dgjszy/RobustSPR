import SPR.N9.Plane.Budget

/-!
# Cap the common cost by the two independent lower bounds on T
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

theorem lam_eq : P.lam * (1 + P.q) = P.q - P.p :=
  div_mul_cancel₀ _ (add_pos one_pos P.qp).ne'
theorem T₁_eq : P.T₁ * (1 + P.q) = (1 + P.p) * (P.q + P.L) := by
  unfold T₁
  linarith only [P.lam_eq,congrArg (fun x => x * P.L) P.lam_eq]

theorem T₁_upper : P.T₁ < P.q + P.L := by
  apply lt_of_mul_lt_mul_right _ (add_pos one_pos P.qp).le
  rw [P.T₁_eq,mul_comm (P.q + P.L)]
  exact mul_lt_mul_of_pos_right (add_lt_add_right P.pq _) (add_pos P.qp P.Lp)

theorem T₁_lower : P.p + P.b < P.Γ * P.T₁ := by
  rw [Γ,div_mul_eq_mul_div,lt_div_iff₀
    (add_pos_of_pos_of_nonneg (add_pos P.pp P.hp) P.ell0)]
  have h := mul_pos (add_pos P.pp P.hp) (mul_pos P.lp (sub_pos.mpr P.L1))
  unfold T₁ L at *
  linarith only [h,mul_nonneg (sub_pos.mpr P.bh).le P.ell0]

theorem T_lower : P.p + P.b < P.T := P.T₁_lower.trans_le (le_max_right _ _)
theorem V₁ : P.V * P.T₁ < P.lam * (1 + P.p) := by
  apply lt_of_mul_lt_mul_right _ (add_pos one_pos P.qp).le
  rw [mul_assoc,P.T₁_eq,mul_right_comm P.lam,P.lam_eq,V,div_mul_eq_mul_div,
    div_lt_iff₀ (add_pos P.vp P.Lp)]
  linarith only [mul_pos (add_pos one_pos P.pp)
    (mul_pos (add_pos P.pp P.Lp) (sub_pos.mpr P.vq))]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem U_upper : P.U₀ < P.q + P.b := by
  have h : 1 < P.n * (P.q + P.b) := by
    rw [n,add_mul,one_div_mul_cancel (add_pos P.qp P.bp).ne']
    exact lt_add_of_pos_right _ (mul_pos
      (div_pos (sub_pos.mpr P.pv) (mul_pos (add_pos P.pp P.bp) (add_pos P.vp P.hp)))
      (add_pos P.qp P.bp))
  exact lt_of_mul_lt_mul_left (g.budget.trans h) P.np.le

theorem T_upper : P.T < P.q + P.L := by
  apply max_lt
  · exact g.U_upper.trans_le (add_le_add_right (le_add_of_nonneg_right P.ell0) _)
  exact (mul_le_of_le_one_left P.T₁p.le P.Γ1).trans_lt P.T₁_upper

theorem VT : P.V * P.T < P.cost := by
  rw [T,mul_max_of_nonneg _ _ P.Vp.le]
  apply max_lt
  · rcases le_or_gt P.U₀ 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos P.Vp.le h).trans_lt P.costp
    exact (mul_lt_mul_of_pos_right P.V_cost h).trans
      (by rw [mul_assoc]; exact mul_lt_of_lt_one_right P.costp g.budget)
  rw [mul_left_comm, mul_comm P.Γ]
  exact mul_lt_mul_of_pos_right P.V₁ P.Γp
end Tests
end Data

end
end SPR.N9.Plane
