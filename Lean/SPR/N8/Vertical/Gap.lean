import SPR.N8.Vertical.RatioCross
import SPR.N8.Vertical.EarlyPoint

/-!
# Forcing a joint decrease of the early quadratic radius
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem angle (h : Early P.toLayout Q) (hm : P.b < P.M.m) :
    2 * (F.O - F.A) * (F.O - F.B) ≤
      (F.O - C.e) * (1 + F.u * F.k / F.s + 2 * F.O - (F.A + F.B)) := by
  obtain ⟨h₁,h₂,h₃⟩ := p.first_point p.a (P.ac.trans P.cd) F.At
  obtain ⟨h₄,h₅,h₆⟩ := p.first_point p.b (P.bc.trans P.cd) F.Bt
  have ha := (P.both P.ap P.qa).1
  have hx := sub_pos.mpr F.At
  have hu := sub_pos.mpr (P.ab.trans P.bu)
  have hd : 0 < dist C.m C.e F.A :=
    pos_of_mul_pos_right (h₁ ▸ (show 0 < (1-F.A)^2*P.L.val P.a by positivity)) p.first.dp.le
  have he := P.strong h hm
  rw [div_pow,div_mul_div_comm,div_lt_div_iff₀ (sq_pos_of_pos P.ap) (mul_pos ha hu)] at he
  apply stretch F.bp F.ba (F.ai.trans F.io) F.ot (div_pos (mul_pos F.up F.kp) F.sp)
    (p.upper h).1 hd
  exact cross P.dp P.ud p.first.dp F.At F.Bt h₁ h₂ h₃ h₄ h₅ h₆ (by
    convert he using 1 <;> ac_rfl)

end Mapped

end
end SPR.N8.Vertical
