import SPR.N9.FreeUnit.Core

/-!
# The same odd gap controls the scale, penalty and spacing
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def H := V.n - V.A
def Pₐ := V.A ^ 2 + V.A * V.ξ + V.ξ ^ 2
def coeff := (V.q + V.A + V.ξ) / V.Pₐ
def ch := 1 + V.H / V.k + V.H / (V.k - V.ξ) * (1 + (V.n - V.k) / V.k)
def fee := V.p₀/(V.k - V.ξ) + V.p₀*(V.n - V.ξ) / (V.k * (V.k + (V.n - V.ξ)))
def length := 1 + V.A + V.ξ

theorem Hp : 0 < V.H := sub_pos.mpr (V.mono V.src.Kn)

theorem Pₐp : 0 < V.Pₐ := by
  have := V.Ap
  have := V.ξp
  unfold Pₐ
  positivity

theorem H_eq : V.H = (V.src.n - V.src.K) / V.unit := V.dist _ _
theorem H_left : V.H = V.E + V.D * V.κ := by rw [H,V.n_eq,V.Dκ]; ring
theorem H_right : V.H = V.κ + (1 - V.m) * V.E := by
  rw [H,sub_mul,one_mul,V.mE,V.κ_eq,V.n_eq,V.k_eq]
  ring

theorem Pₐ_eq : V.Pₐ = V.src.oddMass / V.unit ^ 2 := by
  have := V.pos
  unfold Pₐ A ξ loc oddMass
  field_simp

theorem coeff_eq : V.coeff = V.src.roomSlope * V.unit := by
  have := V.pos
  have := V.src.oddMass_pos
  rw [coeff,V.Pₐ_eq,q,A,ξ,loc,loc,loc,← add_div,← add_div,roomSlope]
  field_simp

theorem ch_eq : V.ch = 1 + V.src.roomCost := by
  rw [ch,V.H_eq,n,k,ξ,V.dist,V.dist,loc,div_div_div_cancel_right₀ V.pos.ne',
    div_div_div_cancel_right₀ V.pos.ne',div_div_div_cancel_right₀ V.pos.ne']
  exact add_assoc _ _ _

theorem fee_eq : V.fee = V.src.oddPenalty := by
  rw [fee,k,n,ξ,V.dist,V.dist,p₀,loc,div_div_div_cancel_right₀ V.pos.ne',
    ← add_div,div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_pos V.pos V.pos).ne']
  rfl

theorem ch_gt : 1 < V.ch := by
  rw [V.ch_eq]
  exact lt_add_of_pos_right _ V.src.roomCost_pos
theorem fee_pos : 0 < V.fee := V.fee_eq.symm ▸ V.src.oddPenalty_pos

theorem multiplier_eq : 1 + V.H * V.coeff = V.src.roomMultiplier := by
  rw [V.coeff_eq,V.H_eq,roomMultiplier,mul_comm V.src.roomSlope,← mul_assoc,
    div_mul_cancel₀ _ V.pos.ne']

theorem odd_scale : V.Pₐ * (1 - V.θ) < V.κ * V.H := by
  rw [V.Pₐ_eq,V.H_eq,κ,div_mul_div_comm,sq,div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right V.src.simple_scale (mul_pos V.pos V.pos)

theorem s_share : 1 < V.S * (1 + V.r₁*(1 + V.H * V.coeff)) := by
  rw [V.multiplier_eq]
  exact V.src.room_share_s


end SPR.N9.FreeUnit.Chart
end
