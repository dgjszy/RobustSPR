import SPR.N8.Tail66.Weighted
import SPR.N8.Tail66.Twice
import SPR.N8.Tail66.Beyond

/-!
# A large constant requires a large cubic coefficient and a negative center
-/

namespace SPR.N8.Tail66

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

include R

/-- This alternative needs no initial discriminant restriction. -/
theorem largeCase (h : B.y ^ 2 ≤ B.L.p) : 2 * I.ζ < 1 ∧ B.L.m < -B.y := by
  suffices hz : 2*I.ζ < 1 from ⟨hz,beyond R h hz⟩
  by_contra! hn
  obtain ⟨hb,ha,ht⟩ := twice R h hn
  have he := combine I hb ha
  have hp := mul_pos B.xpos B.ypos
  have hi := mul_pos (mul_pos I.po B.upos) (mul_pos (sq_pos_of_pos B.vpos) I.bp)
  linarith only [(readings R h).2.2,mul_le_mul_of_nonneg_right he I.bp.le,
    mul_lt_mul_of_pos_right ht hp,mul_lt_mul_of_pos_right B.uv hi]

end
end SPR.N8.Tail66
