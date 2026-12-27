import SPR.N9.Spur.Axes

/-!
# Actual branch signs, with the early and late contacts kept distinct
-/

namespace SPR.N9.Spur

noncomputable section


open Polynomial Bands Origin SPR.N8
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair)

namespace Source

variable {b : Bool} (B : Source b)

theorem fourth (w : Bool) {t : ℝ} (h : B.D.z false w 2 < t) (k : t < B.D.z false w 3) :
    (B.D.A false w).eval t < 0 := by
  have hi := (B.valid.upper false w (by decide : (1 : Fin 4) < 2)).trans h
  have hj := (B.valid.upper false w (by decide : (0 : Fin 4) < 1)).trans hi
  rw [B.valid.edge_eval]
  exact mul_neg_of_pos_of_neg (B.valid.top _ _) (mul_neg_of_pos_of_neg (mul_pos
    (mul_pos (sub_pos.mpr hj) (sub_pos.mpr hi)) (sub_pos.mpr h)) (sub_neg.mpr k))

theorem lower_sign {t : ℝ} (ht : B.ε < t) (h : (B.D.A false true).eval t < 0) :
    0 < B.H.eval (t - B.ε) := by
  apply pos_of_mul_pos_right _ (sub_pos.mpr ht).le
  rw [B.lower,sub_add_cancel]
  exact neg_pos.mpr h

theorem hτ : 0 < B.H.eval B.layout.τ :=
  B.lower_sign B.et (B.valid.second false true B.et
    (B.start.before false true 1 (by decide) (by decide)))

theorem ha : 0 < B.H.eval B.layout.a :=
  B.lower_sign (B.et.trans (B.tr.trans B.ra))
    (B.valid.second false true (B.early.after false true 0 (by decide) (by decide))
      (B.early.before false true 1 (by decide) (by decide)))

theorem hx : B.H.eval B.layout.x < 0 := by
  apply neg_of_mul_neg_right _ B.layout.xpos.le
  change (B.x - B.ε) * B.H.eval (B.x - B.ε) < 0
  rw [B.lower,sub_add_cancel]
  exact neg_neg_of_pos (B.valid.third false true
    (B.late.after false true 1 (by decide) (by decide))
    (B.late.before false true 2 (by decide) (by decide)))

theorem hy : 0 < B.H.eval B.layout.y :=
  B.lower_sign (sub_pos.mp B.layout.ypos) (B.fourth true
    (B.last.after false true 2 (by decide) (by decide))
    (B.last.before false true 3 (by decide) (by decide)))

theorem hu : B.layout.u * B.H.eval B.layout.u + B.W.eval B.layout.u < 0 := by
  rw [B.higher,show B.layout.u + B.ε = B.u from sub_add_cancel _ _]
  exact neg_neg_of_pos (B.valid.third false false
    (B.mid.after false false 1 (by decide) (by decide))
    (B.mid.before false false 2 (by decide) (by decide)))

theorem hv : 0 < B.layout.v * B.H.eval B.layout.v + B.W.eval B.layout.v := by
  rw [B.higher,show B.layout.v + B.ε = B.v from sub_add_cancel _ _]
  exact neg_pos.mpr (B.fourth false
    (B.mid₂.after false false 2 (by decide) (by decide))
    (B.mid₂.before false false 3 (by decide) (by decide)))

theorem hp : B.layout.p * B.H.eval B.layout.p + B.W.eval B.layout.p < 0 := by
  rw [B.higher,show B.layout.p + B.ε = B.p from sub_add_cancel _ _,B.valid.edge_eval]
  have h₃ := B.right.after false false 3 (by decide) (by decide)
  have h₂ := (B.valid.upper false false (by decide : (2 : Fin 4) < 3)).trans h₃
  have h₁ := (B.valid.upper false false (by decide : (1 : Fin 4) < 2)).trans h₂
  have h₀ := (B.valid.upper false false (by decide : (0 : Fin 4) < 1)).trans h₁
  exact neg_neg_of_pos (mul_pos (B.valid.top _ _) (mul_pos (mul_pos
    (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁)) (sub_pos.mpr h₂)) (sub_pos.mpr h₃)))

end Source

end
end SPR.N9.Spur

