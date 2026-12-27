import SPR.N9.Middle66.Interior

/-!
# Normalize the Hermite remainder before reading the endpoint terms
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

def weight := (T.distances I).A^2*(L.v+I.g)*(L.w-L.v)^2
def bill (L : Frame) :=
  (L.l-L.v)*(L.p-L.h)*(load L/(L.h*(L.h-L.u)^2*(L.h-L.v)))
def normalized := (T.distances I).b^2*L.v*bill L/weight T I

theorem weight_pos : 0 < weight T I :=
  mul_pos (mul_pos (pow_pos (T.distances I).Ap 2) (add_pos L.vpos I.gp))
    (pow_pos (sub_pos.mpr (L.vp.trans L.pw)) 2)

theorem sums (B : Twin66.Quotient L) :
    let G := T.distances I
    G.b^2*B.q.eval L.v ≤ (G.M^2*G.leading+G.constant+normalized T I)*weight T I := by
  let G := T.distances I
  have he : T.bar B ≤ bill L := (T.upper B).1
  have hs : B.q.eval L.v ≤
      G.M^2*L.v*G.ζ+((T.m-L.v)/(T.m*L.p))^2*B.q.eval 0 + L.v*bill L := by
    have hm : 0 < T.m := T.pin.pos
    have hv := L.vpos
    have hp := L.pp
    change _ ≤ (T.m-L.v)^2*L.v*(1+L.W.coeff 4) + _ + _
    rw [Marked.bar] at he
    field_simp at he ⊢
    linarith only [he]
  dsimp only
  rw [add_mul,normalized,div_mul_cancel₀ _ (weight_pos T I).ne',add_mul, mul_assoc
    ((T.distances I).M^2)]
  unfold weight
  rw [T.leading I,T.constant I B]
  change G.b^2*B.q.eval L.v ≤
    G.M^2*(G.b^2*L.v*G.ζ)+G.b^2*((T.m-L.v)/(T.m*L.p))^2*B.q.eval 0+_
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg G.b)]

end
end SPR.N9.Middle66
