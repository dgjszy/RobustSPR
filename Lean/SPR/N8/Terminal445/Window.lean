import SPR.N8.Terminal445.Trace

/-!
# The two forbidden signs expressed in the same pole coordinates
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

def sample (r : ℝ) := r / (T.v * (1 + r))

theorem line {e r : ℝ} (he : T.v < e) (hr : 0 ≤ r) :
    (1 - e * T.sample r) * (1 + r) =
      -(1 - e * (1 / T.v)) * (pole T.v e - r) := by
  have hv := T.vp
  have hg := sub_pos.mpr he
  unfold sample pole
  field_simp
  ring

theorem tail_sign : 0 < low P.G (1 / T.v) := by
  have hn : 1 - P.G.N * (1 / T.v) < 0 := by
    rw [mul_one_div]
    exact sub_neg.mpr ((one_lt_div T.vp).mpr T.vN)
  have hk : 1 - P.G.K * (1 / T.v) < 0 := by
    rw [mul_one_div]
    exact sub_neg.mpr ((one_lt_div T.vp).mpr T.vK)
  exact mul_pos (mul_pos_of_neg_of_neg hk hn) (add_pos zero_lt_one
    (div_pos (one_div_pos.mpr T.vp) P.G.ip))

theorem front {r : ℝ} (hr : 0 ≤ r) :
    (1 + T.sample r / P.G.i) * (1 + r) =
      (1 + (1 / T.v) / P.G.i) * (r + T.σ) := by
  have hv := T.vp
  have hi := P.G.ip
  unfold sample σ
  field_simp
  ring

end Trace

end
end SPR.N8.Terminal445
