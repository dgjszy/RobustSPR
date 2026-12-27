import SPR.N9.Middle66.Tight

/-!
# Recenter the interior reading without changing the physical origin
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

def middle (G : Gaps) (w₀ : ℝ) :=
  (1-G.H)/(1-G.ℓ*turn G) * (G.V*(G.V+turn G+w₀)/((G.V+G.H)*(G.V+w₀))) *
  (G.b*(G.H+G.A)/(G.A*(G.H+G.d)))^2 * (turn G-G.X)^2 *
  ((turn G-G.Y)^2/(G.H*(turn G-G.H)))

def reading (G : Gaps) (z w₀ : ℝ) :=
  G.b^2*G.V*((1/G.ℓ)*(1-G.H)*(z/((G.V+G.H)*(G.H+G.d)^2*G.H)))/
    (G.A^2*(G.V+w₀)*(1/G.w)^2)

theorem form : normalized T I = reading (T.distances I) (load L) I.g := by
  have h : L.h-L.v+(L.v-L.u) = L.h-L.u := by ring
  have hh : 1-(L.h-L.v) = L.p-L.h := by linarith only [T.unit]
  simp only [normalized,weight,bill,reading,Marked.distances,h,hh,add_sub_cancel,one_div,inv_inv]

theorem move (hh : 7*(T.distances I).H < 5)
    (hs : (T.distances I).Budget) :
    let G := T.distances I
    load L*((turn G-G.H)*(1/G.ℓ-turn G)) <
    (G.H+G.A)^2*((turn G-G.X)*(turn G-G.Y))^2*(G.V+turn G+I.g)*(1/G.w)^2 := by
  let G := T.distances I
  have h : turn G < 1 := by
    have hp : G.H < 2*G.Y := by
      linarith only [hs.harmony,mul_pos G.hp (mul_pos G.lp G.yp)]
    unfold turn
    linarith only [hp,hh]
  have ht : L.h < L.v+turn G := by
    have he : L.h-L.v < turn G := high G
    linarith only [he]
  have hl : L.v+turn G < L.l := by linarith only [T.vl,h]
  have he := interior I ht hl
  rw [show L.v+turn G-L.h = turn G-G.H by change _ = turn G-(L.h-L.v);ring,
    show L.l-(L.v+turn G) = 1/G.ℓ-turn G by
      change _ = 1/(1/(L.l-L.v))-turn G
      simp only [one_div,inv_inv]
      ring,show L.h-L.τ = G.H+G.A by change _ = L.h-L.v+(L.v-L.τ);ring,
    show L.w-L.v = 1/G.w by change _ = 1/(1/(L.w-L.v));simp] at he
  have hp : L.V (L.v+turn G) = (turn G-G.X)*(turn G-G.Y) := by
    change (L.v+turn G-L.x)*(L.v+turn G-L.y) = (turn G-(L.x-L.v))*(turn G-(L.y-L.v))
    ring
  rw [hp] at he
  exact he

end
end SPR.N9.Middle66
