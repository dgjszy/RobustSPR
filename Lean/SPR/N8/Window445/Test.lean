import SPR.N8.Window445.Point

/-!
# Evaluating the physical window in unit coordinates
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445

namespace Sample

variable {P : Profile} (S : Sample P)

theorem plus (x : ℝ) : (1+S.t/x)*S.gap = 1+(1/x-1)*S.R := by
  rw [add_mul,one_mul,div_mul_eq_mul_div,S.at_gap,gap,sub_mul,
    div_mul_eq_mul_div,one_mul]
  ring

theorem at_s : (1+S.t/P.G.s)*S.gap = S.den := by
  rw [S.plus,den,Geometry.p]
  ring

theorem at_c : (1+S.t/P.G.c)*S.gap = 1+S.R/P.G.U := by
  have hc := P.G.cp
  have hh := sub_pos.mpr P.G.c1
  rw [S.plus,Geometry.U]
  field_simp

theorem at_delta : (1+P.G.Δ*S.t)*S.gap = S.cost := by
  rw [add_mul,one_mul,mul_assoc,S.at_gap,cost,gap]
  ring

def loss := P.V-S.R*(2*P.U-S.R)

theorem parabola : P.Q.f S.t * P.V * S.gap^2 = S.loss := by
  have hh := P.square (-S.t)
  have he : (1- -S.t)*S.gap = 1 := by
    rw [sub_mul,one_mul,neg_mul,S.at_gap,gap]
    ring
  rw [neg_neg] at hh
  rw [hh,add_mul,← mul_pow,mul_right_comm _ (_-_ ^ 2),← mul_pow,add_mul,mul_right_comm _ P.U,
    he,neg_mul,S.at_gap,loss]
  ring

theorem odd :
    od P.G S.t * S.gap^4 = S.den*(1-S.β)*S.q*(1+S.R/P.G.U) := by
  rw [← S.at_s,← S.at_d,← S.at_j,← S.at_c,od]
  ring

theorem quadratic :
    P.Q.Z S.t * P.V * S.gap^8 = (S.u*S.v)^2 * (S.cost^2 * S.loss) := by
  rw [← S.at_x,← S.at_y,← S.at_delta,← S.parabola,Shape.Z]
  ring

end Sample

end
end SPR.N8.Window445
