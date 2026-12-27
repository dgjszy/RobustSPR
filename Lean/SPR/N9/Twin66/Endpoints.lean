import SPR.N9.Twin66.Readings

/-!
# The two endpoint terms in a common unit
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Gaps
variable (G : Gaps)

def cost := G.R*(G.R-G.X*G.Y*G.ℓ*(1+G.e*G.ℓ/2))
def ratio := G.b/G.A
def leading := G.ζ*(1-G.σ)*(G.w*G.ratio)^2
def low := (G.V-G.A)/(G.V-G.d)*(G.V+G.X)*(G.V+G.Y)*(1+G.V*G.w)/G.V
def constant := G.σ*(G.M/(G.V+G.M)/(G.V+1)*G.low*G.ratio)^2

theorem lp₀ : 0 < G.low := by
  have h := div_pos (sub_pos.mpr G.AV) (sub_pos.mpr G.dv)
  have := G.vp
  have := G.xp
  have := G.yp
  have := G.wp
  unfold low
  positivity

end Gaps

namespace Marked
variable (T : Marked L) (I : Plot L)

include T in
theorem unit_scale : L.v + 1 = L.p := by linarith only [T.unit]

theorem low : (T.distances I).low =
    L.τ/L.u*L.x*L.y*L.w/L.v / (L.w-L.v) := by
  have hw := sub_pos.mpr (L.vp.trans L.pw)
  have hv := L.vpos
  have hu := L.up
  simp only [Gaps.low,distances,sub_sub_cancel,add_sub_cancel]
  field_simp
  ring

theorem leading :
    let G := T.distances I
    G.leading * (G.A^2*(L.v+I.g)*(L.w-L.v)^2) = G.b^2*L.v*(1+L.W.coeff 4) := by
  have hs := add_pos L.vpos I.gp
  have hw := sub_pos.mpr (L.vp.trans L.pw)
  have ha := sub_pos.mpr L.τv
  simp only [Gaps.leading,Gaps.ratio,distances]
  field_simp
  ring

theorem constant (B : Quotient L) :
    let G := T.distances I
    G.constant * (G.A^2*(L.v+I.g)*(L.w-L.v)^2) =
      G.b^2*((T.m-L.v)/(T.m*L.p))^2*B.q.eval 0 := by
  have hs := add_pos L.vpos I.gp
  have hw := sub_pos.mpr (L.vp.trans L.pw)
  have ha := sub_pos.mpr L.τv
  have hu := L.up
  have hv := L.vpos
  have hp := L.pp
  have hm : 0 < T.m := T.pin.pos
  have h₀ : B.q.eval 0 = I.g*(L.τ/L.u*L.x*L.y*L.w/L.v)^2 := by
    field_simp
    linarith only [B.origin I]
  simp only [Gaps.constant,T.low]
  simp only [Gaps.ratio,distances,add_sub_cancel,T.unit_scale,h₀]
  field_simp

end Marked

end
end SPR.N9.Twin66
