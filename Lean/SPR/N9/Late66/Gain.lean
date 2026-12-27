import SPR.N9.Late66.Gap

/-!
# The normalized lower price for arbitrary quartic leading coefficient
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

variable (T : Marked L) (K : Remainder P) (R : Roots P)

include T in
theorem saved_price :
    (1+L.W.coeff 4)*(L.p-I.Ω)*gap R*I.Y L.p ≤ L.U L.p*K.C L.p*(1-gap R) := by
  have he := mul_le_mul_of_nonneg_left (capital T R) (R.front_pos
    (L.uv.trans L.vp).le I.pW).le
  rw [←K.first,R.product,←R.factor (L.uv.trans L.vp).le I.pW,Plot.b]
  linarith only [he]

theorem unit_z :
    let G := T.distances I
    (G.a-G.R)*G.q = G.i*((1+L.W.coeff 4)*(L.p-I.Ω)) := by
  let G := T.distances I
  have ha : G.a*G.q = G.i*(1+L.W.coeff 4) := by
    change G.a*G.q = G.i*G.ζ
    rw [Gaps.a,div_mul_cancel₀ _ G.qp.ne',mul_comm]
  have hb : L.p-I.Ω = 1-G.ω := by
    change _ = 1-(I.Ω-L.v)
    linarith only [T.unit]
  rw [hb]
  change (G.a-G.a*G.ω)*G.q = G.i*((1+L.W.coeff 4)*(1-G.ω))
  rw [←mul_assoc,←ha]
  ring

theorem floor :
    let G := T.distances I
    (G.a-G.R)*G.q*gap R/(1-gap R) ≤ multiplier T K := by
  dsimp only
  rw [unit_z T]
  have h := saved_price T K R
  have hp := yp I
  rw [multiplier,div_le_iff₀ (sub_pos.mpr (gap_lt T R)),
    ←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h (T.distances I).ip.le]

end
end SPR.N9.Late66
