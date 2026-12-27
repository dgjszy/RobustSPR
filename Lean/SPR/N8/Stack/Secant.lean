import SPR.N8.Stack.Remainder
import SPR.N8.Stack.Contact
import SPR.N8.Stack.Width
import SPR.N8.Stack.Monotone

/-!
# The pointwise strict inequality for every enlarged rate and chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem reading :
    B.rel A.y = B.ψ A.y A.c * B.χ A.y A.j *
      ((1 + B.t) * B.D.eval A.y / B.D.eval A.x) := by
  have hd := sub_pos.mpr A.dx
  have h₁ := sub_pos.mpr (A.ca.trans (A.ab.trans A.bx))
  have h₂ := sub_pos.mpr ((A.xy.trans A.yh).trans A.hj)
  have hp := B.dw.pos _ A.xp
  have hm := B.mp
  have hu : 1+B.t = (A.y-A.d)/(A.x-A.d) := by
    unfold t
    field_simp
    ring
  rw [rel,B.sx,B.sy,third,third,ψ,χ,hu,← neg_sub A.x A.c,← neg_sub A.x A.d]
  field_simp
  ring

theorem strictly :
    (1 + (1 + B.X * Middle.slope B.D A.x - B.total) * B.t) * B.den <
      (1 + B.t) * B.D.eval A.y / B.D.eval A.x := by
  have he := B.lowerR
  rw [B.tangent_eq] at he
  have hc := B.ψpos A.xy (A.ca.trans (A.ab.trans A.bx))
  have hj := B.χpos A.xy (A.yh.trans A.hj)
  apply lt_of_mul_lt_mul_left _ (mul_pos hc hj).le
  have hh := B.rel_lower A.xy B.xt
  rw [B.reading] at hh
  refine lt_of_lt_of_le ?_ hh
  convert! mul_lt_mul_of_pos_left he (mul_pos hc B.dp) using 1
  unfold den
  ring

theorem wins : Secant.wins B.t B.total B.den := by
  by_contra hh
  have h := (Secant.five B.tp B.ep B.eb.le (B.eb.trans B.ba).le B.αp.le).1
  have hw := Secant.weighted A.xp B.dw h hh
  rw [B.xf,show A.x*(1+B.e*B.t) = A.y by
    rw [mul_add,mul_one,← mul_assoc,B.xf,B.xt]; ring] at hw
  have hv := B.strictly
  rw [Middle.slope,lt_div_iff₀ (B.dw.pos _ A.xp)] at hv
  have hd := B.dw.pos _ A.xp
  field_simp at hv
  unfold total den at hv
  linarith only [hv,hw]

theorem total_gt : 1 < B.total :=
  Secant.total B.tp (by
    have ha := B.ap
    have hb := B.bp
    have hc := B.αp
    unfold total Secant.size
    positivity) (Secant.five B.tp B.ep B.eb.le (B.eb.trans B.ba).le B.αp.le).2 B.wins

theorem test {a b c s : ℝ} (ha : B.a ≤ a) (hb : B.b ≤ b) (hc : B.α ≤ c)
    (hs : 0 < s) (ht : B.t ≤ 1 / s - 1) : Stack.tangent a b c s :=
  Secant.monotone (B.ap.trans_le ha) (B.bp.trans_le hb) (B.αp.trans_le hc) B.tp hs ht
    (Secant.lift B.tp B.ap.le B.bp.le B.αp.le ha hb hc B.total_gt B.wins)

end Model

end
end SPR.N8.Stack
