import SPR.N8.Triple.Direct
import SPR.N8.Triple.Necessary

/-!
# Only a strictly harmful quartic coefficient can survive
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates

namespace Link

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

theorem harm (A : Upper B) : 0 < e B ∧ A.Λ < B.l := by
  have hh : 0 < e B*(B.l-A.Λ) := by
    by_contra! hs
    have hn := U.necessary A (d := 0) (w := 0) (by simpa using hs)
      (by simpa using W.rp.le) (by simpa using W.r1.le)
    rw [add_zero] at hn
    exact W.direct.asymm hn
  have ha := pos_of_mul_pos_right hh (en B)
  exact ⟨pos_of_mul_pos_left hh ha.le,sub_pos.mp ha⟩

end Link

end
end SPR.N8.Triple
