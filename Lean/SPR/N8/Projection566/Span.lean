import SPR.N8.Projection566.Odd

/-!
# The joint spacing condition translated to reciprocal form
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def base := max P.g P.src.i

theorem base_i : P.src.i ≤ P.base := le_max_right _ _
theorem base_g : P.g ≤ P.base := le_max_left _ _
theorem base_A : P.base ≤ P.src.A := max_le P.src.sA P.src.iA.le
theorem base_e : P.e < P.base := (P.e1.trans P.g1).trans_le P.base_g
theorem base_p : 0 < P.base := P.ep.trans P.base_e

theorem wide : 0 < 1 - (P.base + P.ε) * P.N := by
  have h := (P.spread_at P.base_i P.base_A).1
  rw [N, mul_one_div]
  exact sub_pos.mpr ((div_lt_one P.src.np).mpr h)

theorem narrow_κ :
    P.κ ≤ 1 / (P.base + P.ε *
      (1 + (P.base - P.e) * P.N / (1 - (P.base + P.ε) * P.N))) := by
  have hp := P.wide
  have ht := P.spread_at P.base_i P.base_A
  have hu := P.Np
  have he := P.εp
  have ha := P.base_p
  have hc := sub_pos.mpr P.base_e
  refine (one_div_lt_one_div_of_lt (by positivity) ?_).le
  apply lt_of_eq_of_lt _ ht.2
  rw [mul_div_assoc P.ε (1 - P.N)]
  congr 2
  rw [eq_div_iff hp.ne', add_mul, div_mul_cancel₀ _ hp.ne']
  unfold ε
  ring

theorem narrow_N :
    P.N ≤ 1 / (P.base + P.ε + √(P.ε * (P.base - P.e))) := by
  have hp := P.base_p
  have he := P.εp
  have h := P.spread_sq P.base_i P.base_A
  have hv := (P.spread_at P.base_i P.base_A).1
  have hw : 0 ≤ P.src.n - P.base - P.ε := by linarith only [hv]
  have hc := (Real.sqrt_le_iff.mpr ⟨hw, h.le⟩)
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hc])

end Profile

end
end SPR.N8.Projection566
