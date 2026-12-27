import SPR.N9.Descent.Compare
import SPR.N9.Pencil.Attain

/-!
# The fifth position of the very same model supplies the strict comparison
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil
open Polynomial FrameBound Pencil.Middle

variable {ptn : Pattern} [Trail ptn]
variable (M : Limit.Model ptn)

/-- The position immediately before the four reciprocal rows. -/
def fifthRow : Node M where
  T := M.t 5
  weak := M.left 5 5 (by decide) (by rw [Trail.same _ (by decide)]; decide)

theorem fifth_lt : (fifthRow M).T < (E M).γ :=
  by
      have hz := M.before 5 (Pencil.tp M 5 (by decide)) false 2 (by
        unfold Pattern.source
        rw [Trail.positive,Trail.same _ (by decide)]; decide)
      rw [Trail.same _ (by decide)] at hz
      exact hz

theorem fifth_large : 1 < (fifthRow M).x :=
  (one_lt_div (fifthRow M).tp).mpr ((fifth_lt M).trans (tracks M).last)

theorem beyond (N : Node M) (hx : 1 < N.x)
    (h : (M.D.Q true false).eval N.T = 0) :
    fee (frame M) N.x < N.Q := by
  let F := frame M
  have hc := sub_pos.mpr ((ci F).trans hx)
  have hf := sub_pos.mpr ((F.xp.trans F.S.L.lt).trans hx)
  have hh : N.Q * N.x * (N.x - F.c) * (N.x - F.ξ) * (-N.B (E M).γ) =
      (N.x - F.r) * (N.x - F.s) * (N.x - F.α) * (N.x - 1) := by
    have he := N.contact h
    rw [N.upper,N.lowerH] at he
    unfold F
    linarith only [he]
  have hl : -N.B (E M).γ < N.x - 1 := by linarith only [N.Bγ]
  have hz := mul_lt_mul_of_pos_left hl (mul_pos (mul_pos (mul_pos N.qp N.xp) hc) hf)
  rw [← show F = frame M from rfl,fee,g]
  rw [show 1 - F.α / N.x = (N.x - F.α) / N.x by rw [sub_div,div_self N.xp.ne']]
  rw [div_mul_div_comm,div_lt_iff₀ (mul_pos N.xp (mul_pos hc hf))]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hx).le
  linarith only [hh,hz]

theorem drop_price : price M < (fifthRow M).Q :=
  (fifth (frame M) (raw M) (fifth_large M)).trans_lt
    (beyond M _ (fifth_large M) (by have h := M.contact 5; rw [Trail.same _ (by decide)] at h; exact h))

/-- In the reciprocal units the fifth J value is strictly smaller than
the actual maximum. This is the strict input to the secant comparison. -/
theorem drop : inverseMax M < quot M (fifthRow M) := by
  rw [← Middle.normalize M,inverseMax]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (drop_price M) (M.lead true))
    (mul_pos (mul_pos (M.lead false) (Pencil.Middle.bp M)) (E M).μp)
end
end SPR.N9.Descent

