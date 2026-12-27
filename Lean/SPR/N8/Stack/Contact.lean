import SPR.N8.Stack.Rates

/-!
# Logarithmic derivative and value at the two fourth-cell rows
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

open Fourth Filter Topology

theorem tangent :
    B.L.rate A.x + B.R.rate A.x + 2 * (1 / (A.x - A.v)) + 2 * (1 / (A.x - A.u)) =
      1 / (A.x - A.c) + 1 / (A.x - A.d) + 1 / (A.x - A.j) + Middle.slope B.D A.x := by
  have he : Rate A.x (fun z => B.D.eval z) (Middle.slope B.D A.x) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.dw.pos _ A.xp).ne']
    exact B.D.hasDerivAt _
  have hz : A.S.eval A.x+(-B.m*third A.toLayout A.x)*B.D.eval A.x = 0 := by
    rw [B.sx]
    ring
  have hc := A.ca.trans (A.ab.trans A.bx)
  have hj := (A.xy.trans A.yh).trans A.hj
  have ht := ((Rate.constant (-B.m)).mul (((Rate.linear hc.ne').mul
    (Rate.linear A.dx.ne')).mul (Rate.linear hj.ne))).mul he
  have hm : IsLocalMin (fun t => A.S.eval t+(-B.m*third A.toLayout t)*B.D.eval t) A.x := by
    filter_upwards [lt_mem_nhds A.xp] with t hp
    rw [hz]
    linarith only [B.left _ hp]
  have h := (B.rate A.vx A.px).equal ht hm hz A.px
  linear_combination h

theorem tangent_eq :
    (B.R.rate A.x - 1 / (A.x - A.j)) * (A.y - A.x) =
      (1 + B.X * Middle.slope B.D A.x - B.total) * B.t := by
  have hp : B.X*(1/(A.x-A.d)) = 1 := by
    rw [mul_one_div]
    exact div_self B.Xp.ne'
  rw [← B.xt]
  have hc : B.c = B.X/(A.x-A.c) := rfl
  have ha : B.a = B.X/(A.x-A.v) := rfl
  have hb : B.b = B.X/(A.x-A.u) := rfl
  rw [total,Secant.size,α,hc,ha,hb]
  linear_combination B.t*B.X*B.tangent + B.t*hp

end Model

end
end SPR.N8.Stack
