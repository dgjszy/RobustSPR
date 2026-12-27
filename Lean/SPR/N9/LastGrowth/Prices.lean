import SPR.N9.LastGrowth.Odd

/-!
# A common price for the two remote roots including the actual third-axis factors
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem J_price {J : ℝ[X]} (h : Peel M.upper J M.b M.u M.w) :
    M.fee M.y + M.fee M.m < growth M.a M.g J := by
  have hh := increase h M.sg.le M.gy
  have ha := h.pos M.Pa
  have hg := h.pos M.Pg
  have hy := sub_pos.mpr M.gy
  have hm := sub_pos.mpr M.gm
  have hy' := sub_pos.mpr M.ay
  have hm' := sub_pos.mpr M.am
  have he := change_lt (mul_pos hy' hm') (mul_pos hy hm) ha hg
    (by rw [mul_comm _ (J.eval M.a)]; exact hh)
  rw [change_mul hy'.ne' hy.ne' hm'.ne' hm.ne'] at he
  unfold fee step growth
  rw [← neg_sub M.y M.a,← neg_sub M.y M.g,← neg_sub M.m M.a,← neg_sub M.m M.g,
    change_neg,change_neg]
  exact he

theorem price_early :
    M.fee M.c + M.fee M.η + M.fee M.ρ + M.fee M.π < 2*(M.fee M.b+M.fee M.u) := by
  have h₁ := step_middle M.ab M.bρ (M.ρη.trans (M.ηu.trans M.ug))
  have h₂ := step_middle M.ab (M.bρ.trans M.ρη) (M.ηu.trans M.ug)
  have h₃ := step_middle M.au M.uc (M.cs.trans M.sg)
  have h₄ := step_middle M.au (M.uc.trans M.cπ) (M.πi.trans M.ig)
  unfold fee
  linarith only [h₁,h₂,h₃,h₄]

theorem reserve :
    M.fee M.i + M.fee M.k + M.fee M.n + 2*M.fee M.w + M.fee M.y + M.fee M.m <
    M.fee M.d + M.fee M.j + M.fee M.z + M.fee M.B + M.fee M.L + M.fee M.o +
    M.fee M.γ + M.fee M.δ := by
  obtain ⟨J,hJ⟩ := M.obtain_upper
  have hr := hJ.rate M.Pa M.Pg
  have he := M.E_price
  have ha := M.X_price
  have hb := M.price_early
  have hc := M.J_price hJ
  unfold fee at *
  linarith only [hr,he,ha,hb,hc,M.upper_price]

end
end SPR.N9.LastSeven.Face
