import SPR.N8.Projection566.Switch

/-!
# The upper bound on the reciprocal of the third-cell contact
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem Λp : 0 < P.Λ := by
  have h := P.Lp
  have he := P.ep
  have hp := P.up
  have hk := P.κp
  have hn := P.Np
  have hk' := sub_pos.mpr P.κ1
  have hn' := sub_pos.mpr P.N1
  unfold Λ
  positivity

theorem ΛA : P.Λ*(P.src.A+1) < P.src.A-1 := by
  have he := P.ep
  have hp := P.up
  have hk := P.κp
  have hn := P.Np
  have ha := zero_lt_one.trans P.src.wA
  have h := P.paid
  unfold Λ
  field_simp at h ⊢
  exact h

theorem Λ1 : P.Λ < 1 := by
  apply lt_of_mul_lt_mul_right _ (add_pos (zero_lt_one.trans P.src.wA) zero_lt_one).le
  linarith only [P.ΛA]

theorem T0 : P.V < (1-P.Λ)/(1+P.Λ) := by
  have h := P.ΛA
  have hl := P.Λp
  have hv := P.src.vp
  have ha := zero_lt_one.trans P.src.wA
  apply (one_div_lt_one_div_of_lt ha P.src.Av).trans
  rw [div_lt_div_iff₀ ha (by positivity)]
  linarith only [h]

theorem Λ_eq :
    P.Λ = P.u*P.G*(1-P.κ)*(1-P.N) / ((1+P.u)*P.σ*(1+P.e*(P.κ+P.N))) := by
  rw [Λ,L]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Profile

end
end SPR.N8.Projection566
