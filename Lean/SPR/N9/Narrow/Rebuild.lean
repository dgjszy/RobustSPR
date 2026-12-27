import SPR.N9.Narrow.Ledger

/-!
# Reconstructing both prices with the original convex weights
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def tailList := [S.Z,S.N,S.R₁]
def lowPrice := S.layer 1 2 * S.part S.J S.L₁ *
  ((S.K::S.tailList).map S.entry).prod
def highPrice := S.layer 0 1 * (S.part S.J S.L₁ * S.part S.K S.y * S.part S.V S.y) *
  (S.tailList.map S.entry).prod

theorem original_fee :
    S.m * S.lowPrice.fee + (1 - S.m) * S.highPrice.fee =
      S.core S.f₀ S.t₀ - S.m * S.supplement := by
  simp only [lowPrice,highPrice,tailList,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Triple.fee_prod,entry,layer,part,S.due_one,S.due_zero,
    Nat.cast_one,Nat.cast_ofNat,core,highSide]
  ring

theorem original_mul :
    S.m * S.lowPrice.mul = S.Y * S.low ∧ (1 - S.m) * S.highPrice.mul = S.Y * S.high S.B := by
  simp only [lowPrice,highPrice,tailList,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Triple.mul_prod,entry,layer,part,← S.facV,S.facY,S.Y_product,
    extra,low,S.match_high,u₀,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero,
    div_eq_mul_inv]
  constructor <;> ring

theorem original_rate :
    S.lowPrice.rate = S.eRate S.b + S.hatP ∧ S.highPrice.rate = S.eRate S.b - S.hatY := by
  have he := S.second_rate
  rw [mul_div_assoc] at he
  change S.eRate S.b = S.eb + 2 / S.δ + 2 * hat S.B S.V + hat S.B S.K + hat S.B S.J -
    hat S.B S.L₁ + hat S.B S.Z + hat S.B S.N + hat S.B S.R₁ at he
  simp only [lowPrice,highPrice,tailList,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Triple.rate_prod,entry,layer,part,he,u₀,hatY,hatP,
    Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,one_mul,zero_mul,zero_div,add_zero]
  constructor <;> ring

end Site

end
end SPR.N9.Billing

