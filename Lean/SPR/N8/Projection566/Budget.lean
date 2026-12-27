import SPR.N8.Projection566.Far

/-!
# A pair of late roots charges the slope twice
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def debit := P.ε * P.N / (1 - P.N)
def budget := 1 - 2 * P.debit

theorem debit_pos : 0 < P.debit :=
  div_pos (mul_pos P.εp P.Np) (sub_pos.mpr P.N1)

theorem rate :
    P.L + P.debit + P.ε * P.κ / (1 - P.κ) < 1 := by
  rw [debit, mul_div_assoc, mul_div_assoc, add_assoc,
    add_comm (P.ε * _), ← mul_add]
  exact P.slope

theorem L_lt : P.L < P.budget := by
  have he : P.debit < P.ε * P.κ / (1 - P.κ) := by
    rw [debit, div_lt_div_iff₀ (sub_pos.mpr P.N1) (sub_pos.mpr P.κ1)]
    linarith only [mul_lt_mul_of_pos_left P.Nκ P.εp]
  rw [budget]
  linarith only [he, P.rate]

theorem budget_pos : 0 < P.budget := P.Lp.trans P.L_lt
theorem L1 : P.L < 1 :=
  P.L_lt.trans (sub_lt_self _ (mul_pos (by norm_num) P.debit_pos))

theorem earn : P.u * P.G < P.σ * P.budget :=
  (div_lt_iff₀ P.σp).mp P.L_lt |>.trans_eq (mul_comm _ _)

theorem n_rate : P.N ≤ 1 / (1 + 2 * P.ε / (1 - P.L)) := by
  have h := sub_pos.mpr P.L1
  have he := P.εp
  have hn := sub_pos.mpr P.N1
  have hh := P.L_lt
  rw [budget, debit] at hh
  field_simp at hh ⊢
  linarith only [hh]

end Profile

end
end SPR.N8.Projection566
