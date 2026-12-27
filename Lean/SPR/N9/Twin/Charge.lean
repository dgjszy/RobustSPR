import SPR.N9.Twin.Values

/-!
# A common lower price from two explicit factors
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost
def price (P : Panel) := 1 / (P.E - P.B) + (P.b - P.X) / ((P.X - P.B) * (P.b - P.H))
def front (P : Panel) (x : ℝ) := 1 + price P * (x - P.H)

namespace PanelPrice
variable (P : Panel)
theorem gf : P.G < P.F := P.gb.trans P.bf
theorem bx : P.B < P.X := P.b1.trans P.x1
theorem fx : P.F < P.X := P.f1.trans P.x1
theorem Hb : P.H < P.b := P.h1.trans (P.c1.trans P.cb)
theorem Xb : P.X < P.b := P.xu.trans (P.uc.trans P.cb)
theorem eb : P.B < P.E := (bx P).trans P.xe
theorem ef : P.F < P.E := (fx P).trans P.xe
theorem Gb : P.G < P.b := P.gb.trans ((bx P).trans (Xb P))
theorem pos : 0 < price P :=
  add_pos (one_div_pos.mpr (sub_pos.mpr (eb P))) (div_pos (sub_pos.mpr (Xb P))
    (mul_pos (sub_pos.mpr (bx P)) (sub_pos.mpr (Hb P))))

def A := (P.E - P.G) / (P.E - P.F)
def W := ((P.X - P.G) * (P.b - P.F)) / ((P.X - P.F) * (P.b - P.G))

theorem A_lb : 1 + (P.F - P.G) / (P.E - P.B) < A P := by
  have h := div_lt_div_of_pos_left (sub_pos.mpr (gf P)) (sub_pos.mpr (ef P))
    (sub_lt_sub_left P.bf P.E)
  have h₁ := sub_pos.mpr (ef P)
  refine (add_lt_add_right h 1).trans_eq ?_
  unfold A
  field_simp
  ring

theorem W_lb :
    1 + (P.F - P.G) * (P.b - P.X) / ((P.X - P.B) * (P.b - P.H)) < W P := by
  have ha := sub_pos.mpr (fx P)
  have hb := sub_pos.mpr (Gb P)
  have h := div_lt_div_of_pos_left (mul_pos (sub_pos.mpr (gf P)) (sub_pos.mpr (Xb P)))
    (mul_pos ha hb) (mul_lt_mul (sub_lt_sub_left P.bf P.X)
      (sub_le_sub_left P.hg.le P.b) hb (sub_pos.mpr (bx P)).le)
  refine (add_lt_add_right h 1).trans_eq ?_
  unfold W
  field_simp
  ring

theorem front_gt : 1 < front P P.G := lt_add_of_pos_right _ (mul_pos (pos P) (sub_pos.mpr P.hg))

theorem combination : front P P.F < A P * W P * front P P.G := by
  have h₁ := A_lb P
  have h₂ := W_lb P
  have ht := sub_pos.mpr (gf P)
  have ha := div_pos ht (sub_pos.mpr (eb P))
  have hb := div_pos (mul_pos ht (sub_pos.mpr (Xb P)))
    (mul_pos (sub_pos.mpr (bx P)) (sub_pos.mpr (Hb P)))
  have hw := mul_lt_mul h₁ h₂.le (add_pos one_pos hb) ((add_pos one_pos ha).trans h₁).le
  have hh : 1 + price P * (P.F - P.G) < A P * W P := by
    rw [price,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [mul_comm (P.b - P.X),one_mul]
    linarith only [hw,mul_pos ha hb]
  have hk := mul_pos (pos P) ht
  have he := mul_lt_mul_of_pos_right hh (one_pos.trans (front_gt P))
  have hi := lt_mul_of_one_lt_right hk (front_gt P)
  unfold front at *
  linarith only [he,hi]
end PanelPrice

end
end SPR.N9.Twin
