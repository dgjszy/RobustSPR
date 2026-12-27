import SPR.N9.FreeNorm.Reach
import SPR.N9.FreeNorm.Displacement

/-!
# The normalized lower prices, at the same values of all seven coordinates
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem penalty_scale : 1 / (1 + V.fee) < V.src.Φ V.src.k := by
  rw [V.fee_eq]
  exact V.src.oddPenalty_bound

theorem ν_unit : V.unit = (1 - V.ν) * V.src.v := by
  rw [ν,sub_mul,one_mul,div_mul_cancel₀ _ V.src.vpos.ne']
  rfl

theorem νQ : V.ν * V.Q / V.q = V.src.firstLoss V.src.v := by
  have := V.pos
  have := sub_pos.mpr V.src.zq
  have := V.src.vpos
  unfold Q q ν loc firstLoss
  field_simp

theorem floor_eq :
    V.floor = (1 - V.ν * V.Q / V.q) * (1 + V.Δ / V.q)*
      max (V.Q / V.q) ((1 - V.ξ / V.q) / (1 + V.share)) := by
  have he : 1 - V.ξ / V.q = (V.src.q - V.src.ξ) / (V.src.q - V.src.z) := by
    rw [ξ,q,loc,loc,div_div_div_cancel_right₀ V.pos.ne']
    have := sub_pos.mpr V.src.zq
    field_simp
    ring
  have hh : 1 / (1 + V.share) = V.src.evenDiscount := by
    have := V.src.evenTax_pos
    have := sub_pos.mpr V.src.vq
    unfold share evenDiscount
    field_simp
  rw [div_eq_mul_one_div _ (1 + V.share),he,hh,V.νQ,Q,q,loc,Δ,
    div_div_div_cancel_right₀ V.pos.ne',div_div_div_cancel_right₀ V.pos.ne']
  rfl

theorem floor_six :
    V.floor * (V.mass * (1 / (1 + V.fee)) * (1 / (1 - V.D))) < V.src.thirdCoeff := by
  have he : 1 / (1 - V.D) = (V.src.k - V.src.K) / (V.src.k - V.src.v) := by
    have h := sub_pos.mpr V.src.Kk
    have ht := sub_pos.mpr V.src.vk
    rw [div_eq_div_iff (sub_pos.mpr V.Do).ne' ht.ne',D]
    field_simp
    ring
  rw [he,V.fee_eq]
  exact V.src.floor_sixth


end SPR.N9.FreeUnit.Chart
end
