import SPR.N9.Twin66.Pole
import SPR.N9.Twin66.Endpoints

/-!
# Read the projection at v before estimating the extra quartic cost
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

namespace Marked
variable (T : Marked L) (R : Roots P)

theorem at_v :
    let G := T.distances I
    G.b*P.k*(L.v-R.f)*(L.v-R.g)*(R.a-L.v)*(R.b-L.v) =
      G.R*G.A^2*(L.v+I.g)*(L.w-L.v)^2 := by
  have hv := P.right
  rw [R.eq,Plot.Y,Frame.core,Plot.a] at hv
  dsimp only
  rw [T.radius,Chord66.radius]
  change (L.v-I.β)*P.k*(L.v-R.f)*(L.v-R.g)*(R.a-L.v)*(R.b-L.v) =
    -I.b L.v/(I.W-L.v)*(L.v-L.τ)^2*(L.v+I.g)*(L.w-L.v)^2
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  field_simp
  linarith only [hv]

theorem pay_identity :
    let G := T.distances I
    (1-G.σ)*G.w^2*G.ratio^2*P.k =
      G.a*κ R*(L.v/(L.v-R.f))*(G.b/(L.v-R.g))*(G.ω/(R.a-L.v)) := by
  have ht := T.at_v R
  have hw := sub_pos.mpr (L.vp.trans L.pw)
  have ha := sub_pos.mpr L.τv
  have hg := add_pos L.vpos I.gp
  have hf := sub_pos.mpr (R.fu.trans L.uv)
  have hj := sub_pos.mpr (R.gu.trans L.uv)
  have hb := sub_pos.mpr (L.vp.trans R.pb)
  have hl := sub_pos.mpr R.va
  let G := T.distances I
  have hs : 1-G.σ = L.v/(L.v+I.g) := by
    change 1-I.g/(L.v+I.g) = _
    field_simp
    ring
  change (1-G.σ)*G.w^2*G.ratio^2*P.k = _
  rw [hs]
  change L.v/(L.v+I.g)*(1/(L.w-L.v))^2*(G.b/(L.v-L.τ))^2*P.k =
    G.a*(1/(R.b-L.v))*_*(G.b/(L.v-R.g))*(G.ω/(R.a-L.v))
  change G.b*P.k*(L.v-R.f)*(L.v-R.g)*(R.a-L.v)*(R.b-L.v) =
    G.a*G.ω*(L.v-L.τ)^2*(L.v+I.g)*(L.w-L.v)^2 at ht
  field_simp
  linear_combination G.b*L.v*ht

end Marked

end
end SPR.N9.Twin66
