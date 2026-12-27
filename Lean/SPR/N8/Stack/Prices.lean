import SPR.N8.Stack.Remainder

/-!
# Two chord comparisons with the lower odd root retained
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def price (u : ℝ) :=
  B.ψ u 0 * B.ψ u A.c * B.ψ u A.d * B.χ u A.j * B.ψ u A.u * B.ψ u A.v * B.χ u A.N

theorem ledger :
    B.ψ A.y 0 * B.ψ A.y A.d * B.χ A.y A.j * B.χ A.y B.G ≤
      B.ψ A.y A.u * B.ψ A.y A.i * B.χ A.y A.h * B.χ A.y A.l * B.χ A.y A.n := by
  have h := B.main
  unfold chord at h
  dsimp only at h
  rw [B.ψdist A.xy A.xp,B.ψdist A.xy A.dx,B.χdist A.xy (A.yh.trans A.hj),
    B.χdist A.xy (A.yh.trans B.hG),B.ψdist A.xy (A.uv.trans A.vx),
    B.ψdist A.xy (A.iv.trans A.vx),B.χdist A.xy A.yh,B.χdist A.xy (A.yh.trans A.hl),
    B.χdist A.xy A.yn] at h
  exact h

theorem at_y : B.rel A.y < B.price A.y := by
  have h := B.rise
  unfold sharp at h
  dsimp only at h
  rw [B.ψdist A.xy A.xp,B.ψdist A.xy (A.ca.trans (A.ab.trans A.bx)),B.ψdist A.xy A.dx,
    B.χdist A.xy (A.yh.trans A.hj),B.ψdist A.xy (A.uv.trans A.vx),B.ψdist A.xy A.vx,
    B.χdist A.xy A.yN] at h
  rw [ratio,abs_of_pos A.px] at h
  exact (div_le_div_of_nonneg_right (le_abs_self _) A.px.le).trans_lt h

theorem paid {u t : ℝ} (hu : A.x < u) (ht : B.X * t = u - A.x)
    (hh : B.rel u < B.price u) :
    B.lateR u * (1 + B.α * t) * B.ψ u A.u * B.ψ u A.v <
      B.ψ u 0 * B.ψ u A.d * B.χ u A.j * B.χ u A.N := by
  have he := (B.rel_lower hu ht).trans_lt hh
  have ha := B.ψeq A.vx ht
  have hb := B.ψeq (A.uv.trans A.vx) ht
  change B.ψ u A.v = 1+B.a*t at ha
  change B.ψ u A.u = 1+B.b*t at hb
  rw [Secant.prod,← ha,← hb,price] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos (B.ψpos hu (A.ca.trans (A.ab.trans A.bx)))
    (mul_pos (B.ψpos hu A.vx) (B.ψpos hu (A.uv.trans A.vx)))).le
  linarith only [he]

end Model

end
end SPR.N8.Stack
