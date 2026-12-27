import SPR.N8.Infinity.AxisSigns

/-!
# Saturated weak cubics

A single positive reading between the second and third zeros fixes the
scale of a weak cubic. The facts below apply to either orientation.
-/

namespace SPR.N8.Infinity

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- A cubic with all three roots specified in increasing order. -/
structure Three (P : ℝ[X]) (x y z : ℝ) : Prop where
  xy : x < y
  yz : y < z
  lead : 0 < -P.leadingCoeff
  factor : ∀ t, P.eval t = -P.leadingCoeff * (x-t) * (y-t) * (z-t)

namespace Three

variable {P : ℝ[X]} {x y z s t : ℝ}

theorem of_roots (hd : P.natDegree ≤ 3) (hxy : x < y) (hys : y < s) (hsz : s < z)
    (hx : P.eval x = 0) (hy : P.eval y = 0) (hz : P.eval z = 0)
    (hp : 0 < P.eval s) : Three P x y z := by
  have hn : P ≠ 0 := by intro he; simp [he] at hp
  let r : Fin 3 → ℝ := ![x,y,z]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hxy
    · exact hys.trans hsz
  have hr : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have he (t : ℝ) : P.eval t = -P.leadingCoeff * (x-t) * (y-t) * (z-t) := by
    conv_lhs => rw [factor_of_distinct_roots hn hd _ hm.injective hr,Fin.prod_univ_three]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    change P.leadingCoeff * ((t-x)*(t-y)*(t-z)) = _
    ring
  rw [he, mul_assoc (-P.leadingCoeff)] at hp
  exact ⟨hxy,hys.trans hsz,pos_of_mul_pos_left (pos_of_mul_pos_left hp
    (sub_pos.mpr hsz).le) (mul_pos_of_neg_of_neg (sub_neg.mpr (hxy.trans hys))
      (sub_neg.mpr hys)).le,he⟩

theorem middle (h : Three P x y z) (hl : x < t) (hr : t < y) : P.eval t < 0 := by
  rw [h.factor]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg h.lead (sub_neg.mpr hl)) (sub_pos.mpr hr))
    (sub_pos.mpr (hr.trans h.yz))

theorem before (h : Three P x y z) (hl : y < t) (hp : 0 < P.eval t) : t < z := by
  rw [h.factor, mul_assoc (-P.leadingCoeff)] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (mul_pos h.lead
    (mul_pos_of_neg_of_neg (sub_neg.mpr (h.xy.trans hl)) (sub_neg.mpr hl))).le)

theorem after_second (h : Three P x y z) (hl : y < t) (hr : t < z) : 0 < P.eval t := by
  rw [h.factor, mul_assoc (-P.leadingCoeff)]
  exact mul_pos (mul_pos h.lead (mul_pos_of_neg_of_neg (sub_neg.mpr (h.xy.trans hl))
    (sub_neg.mpr hl))) (sub_pos.mpr hr)

end Three

end
end SPR.N8.Infinity
