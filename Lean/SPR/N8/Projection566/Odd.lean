import SPR.N8.Projection566.Profile
import SPR.N8.Projection566.Positions
import SPR.N8.Corridor566.Odd

/-!
# Joint radius and the last two odd roots
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem spread (t : ℝ) (hi : P.src.i ≤ t) (ha : t ≤ P.src.A) :
    t+P.ε < P.src.n ∧ P.ε*(P.src.n-1) < (P.src.k-t)*(P.src.n-t-P.ε) := by
  have h := P.valid.spread
  have he : t+P.ε ≤ P.src.A+(1-P.src.η) := add_le_add_left ha _
  have hk := P.src.Av.trans (P.src.vx.trans P.src.xk)
  have hn := h.1
  have hu := P.εp
  have h₀ := P.src.ip.trans_le hi
  refine ⟨he.trans_lt hn, h.2.trans_le ?_⟩
  change _ ≤ (P.src.k-t)*(P.src.n-t-(1-P.src.η))
  have hh : 0 < P.src.n-P.src.A-(1-P.src.η) := by linarith only [hn]
  gcongr
  exact (sub_pos.mpr (ha.trans_lt hk)).le

theorem spread_at {t : ℝ} (hi : P.src.i ≤ t) (ha : t ≤ P.src.A) :
    t+P.ε < P.src.n ∧
    t+P.ε*(1-P.N)/(1-(t+P.ε)*P.N) < P.src.k := by
  obtain ⟨h, h'⟩ := P.spread _ hi ha
  have hp := P.src.np
  refine ⟨h, ?_⟩
  rw [N, show 1-(t+P.ε)*(1/P.src.n) = (P.src.n-(t+P.ε))/P.src.n by
    field_simp, show 1-1/P.src.n = (P.src.n-1)/P.src.n by field_simp,
    ← mul_div_assoc, div_div_div_cancel_right₀ hp.ne', ← lt_sub_iff_add_lt',
    div_lt_iff₀ (sub_pos.mpr h)]
  linarith only [h']

theorem spread_sq {t : ℝ} (hi : P.src.i ≤ t) (ha : t ≤ P.src.A) :
    P.ε*(t-P.e) < (P.src.n-t-P.ε)^2 := by
  obtain ⟨h,h'⟩ := P.spread _ hi ha
  have hn : 0 < P.src.n-t-P.ε := by linarith only [h]
  have hh := h'.trans (mul_lt_mul_of_pos_right (sub_lt_sub_right P.src.kn _) hn)
  unfold ε at *
  linarith only [hh]

theorem outer :
    P.ε*(1-P.X)^2*P.X*(1-P.Z)^3 < P.Z^2 := by
  have h := P.valid.tail
  have hx := P.src.xp
  have hd := P.src.xp.trans P.src.xδ
  rw [show P.ε*(1-P.X)^2*P.X*(1-P.Z)^3 = P.ε*(1-P.X)^2*(1/P.src.δ)^3/P.X^2 by
    rw [P.δ_eq]
    have hp := P.Xp
    field_simp]
  unfold X Z z ε e
  rw [show 1-1/P.src.x = (P.src.x-1)/P.src.x by field_simp]
  field_simp
  exact h

end Profile

end
end SPR.N8.Projection566
