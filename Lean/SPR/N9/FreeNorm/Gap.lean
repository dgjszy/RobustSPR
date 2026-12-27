import SPR.N9.FreeNorm.Even

/-!
# Late and early readings of the same even tax, including vanishing lengths
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem nk : V.n - V.k - V.β = (1 - V.m - V.b) * V.E := by
  rw [sub_mul,sub_mul,one_mul,V.mE,V.bE,V.k_eq,V.n_eq]
  ring
theorem qk : V.q - V.k = (1 - V.w) * V.Q := by
  rw [sub_mul,one_mul,V.wQ,V.q_eq,V.k_eq]
  ring

theorem gap_n :
    V.β * ((V.E + V.a) * V.n) < (V.n - V.k - V.β) * (V.q - V.k) * (V.q + V.E + V.a) := by
  rw [add_assoc V.q,V.Ea,n,k,q,V.dist,V.dist,loc,loc,β,← sub_div,← add_div]
  simp only [div_mul_div_comm,mul_assoc]
  apply div_lt_div_of_pos_right _ (mul_pos V.pos (mul_pos V.pos V.pos))
  linarith only [V.src.gap_bound]

theorem gap_unit :
    V.b * ((V.E + V.a) * V.n) < (1 - V.m - V.b) * (1 - V.w) * V.Q * (V.q + V.E + V.a) := by
  have h := V.gap_n
  rw [V.nk,V.qk,← V.bE] at h
  apply lt_of_mul_lt_mul_right _ V.Ep.le
  linarith only [h]

theorem gap_unit_t :
    V.b * (V.T * V.n) < (1 - V.m - V.b) * (1 - V.w) * (V.q + V.E) := by
  have h := mul_lt_mul_of_pos_right V.gap_unit (add_pos V.qp V.Ep)
  have ht := mul_pos (mul_pos V.bp V.ap) (mul_pos V.np V.qp)
  apply lt_of_mul_lt_mul_right _ V.Qp.le
  rw [mul_assoc V.b,mul_right_comm V.T,V.TQ]
  apply lt_of_mul_lt_mul_right _ (add_pos (add_pos V.qp V.Ep) V.ap).le
  linarith only [h,ht]

theorem tax_late : V.tax < (V.n - V.k - V.β) * (V.q - V.k) := by
  have := V.pos
  have h := lt_min_iff.mp V.src.product_fee
  rw [V.tax_eq,n,k,q,V.dist,V.dist,β,← sub_div,div_mul_div_comm]
  rw [div_lt_div_iff₀ V.pos (mul_pos V.pos V.pos)]
  have he := (lt_div_iff₀ V.pos).mp h.2
  linarith only [mul_lt_mul_of_pos_right he V.pos]

theorem share_early : V.share < V.b * V.T * (1 + V.G / V.q) := by
  rw [V.share_eq,div_lt_iff₀ V.Qp]
  have h := V.tax_early
  rw [← V.bE,← V.TQ] at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem share_late : V.share < V.b * V.T + (1 - V.m - V.b) * V.E * (1 - V.w) := by
  have h := V.tax_late
  rw [V.nk,V.qk] at h
  rw [V.share_eq,div_lt_iff₀ V.Qp,← V.bE]
  linarith only [h,congrArg (V.b*·) V.TQ]


end SPR.N9.FreeUnit.Chart
end
