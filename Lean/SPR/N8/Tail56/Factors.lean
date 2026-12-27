import SPR.N8.Tail56.Functions
import SPR.N8.Tail56.Quick
import SPR.N8.Tail56.Steady

/-!
# The common factor satisfies the comparison in the chosen branch
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

def fast (B : Data) := decide (B.L.p < B.L.m*B.v)

theorem choice (B : Data) (b : Bool) (h : b = fast B) :
    (b = true → B.L.p < B.L.m*B.m) ∧ (b = false → B.L.m*B.v ≤ B.L.p) := by
  subst b
  unfold fast
  constructor
  · intro he
    have hh := of_decide_eq_true he
    have hp := pos_of_mul_pos_left (B.L.pp.trans hh) B.vpos.le
    exact hh.trans (mul_lt_mul_of_pos_left B.vm hp)
  · intro he
    exact le_of_not_gt (of_decide_eq_false he)

theorem common {b : Bool} (h : b = fast B) (hc : 0 < (meter I b).c) :
    (meter I b).Good (G I b) := by
  let T := meter I b
  have hm := pos_of_mul_pos_right (B.Rpos (B.lower_pos B.hm B.ml)) (sq_nonneg (B.m-B.τ))
  have hr : T.Good (residual B b) := by
    rcases hb : b with _|_
    · have he : residual B b = pairDiv B.L := by
        funext t
        simp [residual,shift,hb]
      rw [hb] at he
      rw [he]
      exact T.steady hb hc _ hm I.radius
    · have he : residual B b = Meter.fastDiv B.L := by
        funext t
        simp only [residual,pairDiv,Meter.fastDiv,shift,hb,if_true,div_eq_mul_inv]
        ring
      rw [hb] at he
      rw [he]
      exact T.quick hb hc _ hm ((choice B b h).1 hb)
  have ha := T.linear hc le_rfl B.τp.le B.τx.le
  have hu := T.linear hc I.bp.le I.bu.le B.ux.le
  have hv := T.linear hc B.rpos.le (B.ra.trans B.av).le B.vx.le
  have hs := T.linear hc B.spos.le B.sv.le B.vx.le
  unfold G M
  simp only [pow_two]
  exact T.product hc (T.product hc hr (T.product hc ha ha))
    (T.product hc (T.product hc (T.product hc hu hu) hv) hs)

end
end SPR.N8.Tail56
