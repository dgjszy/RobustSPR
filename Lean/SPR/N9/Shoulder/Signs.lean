import SPR.N9.Shoulder.Values
import SPR.N9.Shoulder.Chords

/-!
# Last marked row and positive amplitudes at the actual weak roots
-/

namespace SPR.N9.Shoulder

noncomputable section


open Polynomial Origin Shift SPR.N8 SPR.N8.Central SPR.N8.Stack

theorem at_x (L : Layout) : 0 < evenProduct L L.x := by
  have ha := L.αc.trans (L.ca.trans (L.ab.trans L.bx))
  have hh := L.xy.trans L.yh
  exact mul_pos
    (mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (L.rs.trans L.sx))
      (sub_neg.mpr L.sx)) (sub_pos.mpr hh)) (sub_pos.mpr (hh.trans L.hl)))
    (mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ha)
      (sub_neg.mpr (L.iv.trans L.vx))) (sub_pos.mpr L.xk))
      (sub_pos.mpr (L.xy.trans L.yn)))

theorem at_j (L : Layout) (hn : L.j < L.n) : 0 < evenProduct L L.j := by
  have hx := L.xy.trans (L.yh.trans L.hj)
  have ha := L.αc.trans (L.ca.trans (L.ab.trans (L.bx.trans hx)))
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (L.rs.trans (L.sx.trans hx)))
        (sub_neg.mpr (L.sx.trans hx))) (sub_neg.mpr L.hj)) (sub_pos.mpr L.jl))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr ha)
      (sub_neg.mpr (L.iv.trans (L.vx.trans hx)))) (sub_neg.mpr (L.ky.trans (L.yh.trans L.hj))))
      (sub_pos.mpr hn))

variable (B : Block)

theorem jn : B.j < B.n :=
  B.valid.before true false 3 7 (by decide) (by decide) (by decide) (by decide)

theorem amp : 0 < B.amp := mul_pos B.valid.lead (B.valid.top true false)

theorem sj : 0 < (taylor B.ε B.S).eval B.shape.j := by
  rw [B.anchor.full,show oddProduct B.shape B.shape.j = 0 by simp [oddProduct],mul_zero,add_zero]
  exact mul_pos (amp B) (at_j _ (sub_lt_sub_right (jn B) _))

theorem tilt :
    ∃ c : ℝ, 0 < c ∧ (taylor B.ε B.S).eval B.shape.h = c * oddProduct B.shape B.shape.h ∧
      c * oddProduct B.shape B.shape.x < (taylor B.ε B.S).eval B.shape.x := by
  refine ⟨B.cost,mul_pos (lo_pos B) (B.valid.top false false),?_,?_⟩
  · rw [B.anchor.full,show evenProduct B.shape B.shape.h = 0 by simp [evenProduct],
      mul_zero,zero_add]
  rw [B.anchor.full]
  exact lt_add_of_pos_left _ (mul_pos (amp B) (at_x _))

theorem mark (p : Pin B.D 7 true) :
    (taylor B.ε B.S).eval (p.t - B.ε)+
      B.P.coeff 4 * four B.shape (p.t - B.ε) * (taylor B.ε B.E).eval (p.t - B.ε) = 0 := by
  rw [above,sub_add_cancel]
  exact p.zero false true (by decide) (by decide)

theorem hit {up : Bool} (p : Pin B.D 5 up) :
    (taylor B.ε B.S).eval (p.t - B.ε) =
      ((B.D.P false).coeff 3 * third B.shape (p.t - B.ε)) * (taylor B.ε B.W).eval (p.t - B.ε) := by
  rw [below,sub_add_cancel,p.zero true false (by decide) (by decide),zero_add]
end
end SPR.N9.Shoulder

