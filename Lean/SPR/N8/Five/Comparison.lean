import SPR.N8.Five.RootRatio
import SPR.N8.Five.Pole

/-!
# Using the same true odd endpoint at both contacts
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

theorem bound (hm : 0 < B.H.eval B.m) : I.Zend B.m < χ B * I.Aend B.p := by
  let f := fun t => B.H.eval t+I.ω*(t-I.β)*B.V t
  have hp : f B.p < I.ω*I.Aend B.p*B.U B.p := by
    have h := B.hp
    rw [I.gap] at h
    unfold f Aend
    linarith only [h]
  have he : I.ω*I.Zend B.m < f B.m/B.U B.m := by
    unfold f Zend
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (B.Ulate B.vm)]
    linarith only [hm]
  have hg : f B.m/B.U B.m < χ B*(f B.p/B.U B.p) :=
    growth I.rise B.ym B.mp
  have hf := mul_lt_mul_of_pos_left ((div_lt_iff₀ (B.Ulate (vp (B := B)))).mpr hp) (χp B)
  apply lt_of_mul_lt_mul_left _ I.wp.le
  linarith only [he.trans (hg.trans hf)]

theorem small (hm : 0 < B.H.eval B.m) : I.Zend B.m < I.Aend B.p :=
  (I.bound hm).trans (mul_lt_of_lt_one_left I.Aa (χ1 B))

end Interp

end
end SPR.N8.Five
