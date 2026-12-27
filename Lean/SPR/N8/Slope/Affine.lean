import SPR.N8.Slope.Move

/-!
# Explicit elimination of the common slope
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

namespace Record

variable (R : Record)

theorem start (hk : R.k ≤ R.cap) :
    early R.h R.t R.n R.x R.w R.cap R.top ≤ R.i * fee R.h R.n R.x R.w R.cap := by
  have he := R.earlier hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos R.hp)
  unfold early fee M delta big
  unfold terminal M delta big support at he
  linarith only [he]

theorem finish (hk : R.k ≤ R.cap) :
    late R.h R.t R.n R.x R.w R.cap R.top + R.i * gain R.t R.n R.x R.w R.cap < 0 := by
  have he := R.later hk
  unfold late gain
  unfold terminal price at he
  linarith only [he]

theorem positive (hk : R.k ≤ R.cap) :
    0 < fee R.h R.n R.x R.w R.cap ∧ 0 < gain R.t R.n R.x R.w R.cap := by
  have ha := sub_pos.mpr (R.wk.trans R.kx)
  have hb := sub_pos.mpr ((R.wk.trans R.kx).trans R.xn)
  have hc := sub_pos.mpr (R.wk.trans_le hk)
  have hx := R.xp
  have ht := R.tp
  have hw := R.wp
  refine ⟨?_,by unfold gain; positivity⟩
  unfold fee
  linarith only [R.capx,R.np,mul_pos hw R.big_pos,
    mul_pos R.hp (R.kp.trans_le hk),mul_pos R.hp (mul_pos R.np hx)]

end Record

end
end SPR.N8.Slope
