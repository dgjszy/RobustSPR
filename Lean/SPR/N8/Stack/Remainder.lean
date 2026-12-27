import SPR.N8.Stack.Chord

/-!
# Each discarded quadratic term is a value at an actual odd root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

private theorem identity (L : Pair) {x z : ℝ} (h : 0 < L.val x)
    (hz : x ≠ z) (u : ℝ) :
    L.val u / L.val x - (u - z) / (x - z) * (1 + (L.rate x - 1 / (x - z)) * (u - x)) =
      (u - x) ^ 2 * L.val z / (L.val x * (x - z) ^ 2) := by
  have he := sub_ne_zero.mpr hz
  rw [Pair.rate]
  field_simp
  unfold Pair.val quad
  ring

theorem lowerL {u t : ℝ} (ht : B.X * t = u - A.x) :
    B.ψ u A.c * (1 + B.α * t) ≤ B.earlyL u := by
  have hc := A.ca.trans (A.ab.trans A.bx)
  have h := identity B.L B.px.1 hc.ne' u
  have hn := B.L.nn (A.rp.trans A.rc).le
  have he : B.α*t = (B.L.rate A.x-1/(A.x-A.c))*(u-A.x) := by
    rw [← ht,α]
    change (B.X*B.L.rate A.x-B.X/(A.x-A.c))*t = _
    ring
  rw [he,ψ,earlyL,← sub_nonneg,h]
  exact div_nonneg (mul_nonneg (sq_nonneg _) hn) (mul_nonneg B.px.1.le (sq_nonneg _))

theorem lowerR :
    B.χ A.y A.j * (1 + (B.R.rate A.x - 1 / (A.x - A.j)) * (A.y - A.x)) < B.lateR A.y := by
  have hj := (A.xy.trans A.yh).trans A.hj
  have h := identity B.R B.px.2 hj.ne A.y
  rw [χ,lateR,← neg_sub A.y A.j,← neg_sub A.x A.j,neg_div_neg_eq,← sub_pos,h]
  have hn := (B.both (A.xp.trans hj) B.sj).2
  exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr A.xy)) hn)
    (mul_pos B.px.2 (sq_pos_of_ne_zero (sub_ne_zero.mpr hj.ne)))

theorem rel_lower {u t : ℝ} (hu : A.x < u) (ht : B.X * t = u - A.x) :
    B.ψ u A.c * Secant.prod B.a B.b B.α t * B.lateR u ≤ B.rel u := by
  have h₁ := B.ψeq A.vx ht
  have h₂ := B.ψeq (A.uv.trans A.vx) ht
  change B.ψ u A.v = 1+B.a*t at h₁
  change B.ψ u A.u = 1+B.b*t at h₂
  rw [B.rel_eq,Secant.prod,← h₁,← h₂]
  have hp : 0 ≤ B.lateR u := div_nonneg (B.R.nn (A.xp.trans hu).le) B.px.2.le
  linarith only [mul_le_mul_of_nonneg_right (B.lowerL ht)
    (mul_nonneg hp (mul_nonneg (sq_nonneg (B.ψ u A.v)) (sq_nonneg (B.ψ u A.u))))]

end Model

end
end SPR.N8.Stack
