import SPR.N8.Projection566.Budget
import SPR.N8.Corridor566.Window

/-!
# Combining the two-root charge and the early sample tests
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem k_rate : P.κ ≤ 1 / (1 + P.ε / (1 - (P.L + P.debit))) := by
  have h := P.rate
  have hk := sub_pos.mpr P.κ1
  have he := P.εp
  have hp := sub_pos.mpr ((lt_add_of_pos_right _
    (div_pos (mul_pos he P.κp) hk)).trans h)
  rw [← lt_sub_iff_add_lt'] at h
  rw [div_lt_iff₀ hk] at h
  field_simp
  linarith only [h]

theorem debit_eq : P.debit = (1 - P.src.η) / (P.src.n - 1) := by
  have hn := P.src.np
  rw [debit, ε, e, N, show 1 - 1 / P.src.n = (P.src.n - 1) / P.src.n by field_simp,
    mul_one_div, div_div_div_cancel_right₀ hn.ne']

theorem paid_test {t : ℝ} (ht : P.g < t) :
    (1-P.μ*P.budget*((t-P.c)*(t-1))/((t-P.r)*(t-P.g)))/t < P.I := by
  have hp := P.gp.trans ht
  have hr := sub_pos.mpr ((P.ra.trans (P.a1.trans P.g1)).trans ht)
  have hg := sub_pos.mpr ht
  have hi := P.src.ip
  have hh : (t-P.r)*(t-P.g)*((P.src.i-t)/P.src.i) < P.μ*P.budget*((t-P.c)*(t-1)) :=
    P.valid.weighted_window P.budget_pos (by rw [budget, P.debit_eq]; linarith) ht
  rw [I, div_lt_div_iff₀ hp hi, sub_mul, div_mul_eq_mul_div, one_mul, one_mul,
    sub_lt_comm, lt_div_iff₀ (mul_pos hr hg)]
  rw [← mul_div_assoc, div_lt_iff₀ hi] at hh
  linarith only [hh]

end Profile

end
end SPR.N8.Projection566
