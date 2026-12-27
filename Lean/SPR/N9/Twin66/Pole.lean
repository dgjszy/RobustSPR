import SPR.N9.Twin66.Next
import SPR.N9.Twin66.Budget

/-!
# Cost of the first positive root and the last positive root
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

namespace Marked
variable (T : Marked L) (R : Roots P)

def κ := 1/(R.b-L.v)
def c₃ := (R.f+I.g)/((L.v+I.g)*(L.u-R.f))

theorem kpos : 0 < κ R := one_div_pos.mpr (sub_pos.mpr (L.vp.trans R.pb))

theorem cp : 0 < c₃ R :=
  div_pos (add_pos R.fp I.gp) (mul_pos (add_pos L.vpos I.gp) (sub_pos.mpr R.fu))

theorem pole_low : (T.distances I).σ/L.v < c₃ R := by
  change I.g/(L.v+I.g)/L.v < _
  rw [div_div,c₃]
  exact (div_lt_div_of_pos_left I.gp
    (mul_pos (add_pos L.vpos I.gp) (sub_pos.mpr R.fu))
    (mul_lt_mul_of_pos_left ((sub_lt_self L.u R.fp).trans L.uv) (add_pos L.vpos I.gp))).trans
    (div_lt_div_of_pos_right (lt_add_of_pos_left _ R.fp)
      (mul_pos (add_pos L.vpos I.gp) (sub_pos.mpr R.fu)))

theorem pole_high : L.v/(L.v-R.f) ≤ 1+L.v*c₃ R := by
  have hf := sub_pos.mpr (R.fu.trans L.uv)
  have hu := sub_pos.mpr R.fu
  have hg := add_pos L.vpos I.gp
  have h₁ : R.f/(L.v-R.f) < R.f/(L.u-R.f) :=
    div_lt_div_of_pos_left R.fp hu (sub_lt_sub_right L.uv _)
  have h₂ : R.f/(L.u-R.f) ≤ L.v*c₃ R := by
    unfold c₃
    field_simp
    linarith only [mul_pos hf I.gp]
  rw [show L.v/(L.v-R.f) = 1+R.f/(L.v-R.f) by field_simp; ring]
  exact add_le_add_right (h₁.le.trans h₂) _

theorem toll :
    let G := T.distances I
    G.g+c₃ R+2*G.w-G.i+G.q < κ R := by
  have h := R.apply_chord.toll
  have hc := (Chord.early R.tg R.gu L.uv L.vp).cost
  dsimp only
  rw [T.g_eq]
  unfold Roots.loss at h
  simp only [distances,c₃,κ,sub_neg_eq_add] at *
  linarith only [h,hc,show 2/(L.w-L.v) = 2*(1/(L.w-L.v)) by ring]

theorem klt : κ R < (T.distances I).ℓ :=
  one_div_lt_one_div_of_lt (sub_pos.mpr L.vl) (sub_lt_sub_right R.lb _)

end Marked

end
end SPR.N9.Twin66
