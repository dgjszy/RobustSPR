import SPR.N9.Chord66.Touch

/-!
# Retaining one late pole in the derivative bound
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

namespace Link
variable {u v β w Z : ℝ} {f g C : ℝ → ℝ}

private theorem project {A B x y d b e r : ℝ}
    (ha : 0 < A) (hm : B ≤ A) (hb : 0 < b) (he : 0 < e)
    (hd : 0 < d) (hx : 0 < x) (hy : x ≤ y)
    (h : 2*e*(A-B) ≤ b*d*(A+B)*r)
    (ht : A*x*(y+d) = B*(x+d)*y) (hz : 0 < B) :
    e*(y-x) ≤ b*(x+d)*y*r := by
  have hp := add_pos hx hd
  have hq := hx.trans_le hy
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_pos (by norm_num) he).le (sub_nonneg.mpr hm)).trans h)
    (mul_pos (mul_pos hb hd) (add_pos ha hz))
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hm A) (mul_pos hb hd).le) hr)
  apply le_of_mul_le_mul_left _ (mul_pos ha hd)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hp hq).le,
    congrArg (fun z => e*z) ht]

theorem split (h : Link u v β f g) (hb : β < u) (hv : u < v)
    (hw : v < w) (hz : w ≤ Z)
    (hu : f u*(Z-u) = g u*(w-u)) (ht : f v*(Z-v) = g v*(w-v)) :
    ∃ a b, Rate v f a ∧ Rate v g b ∧
      (u-β)*((Z-v)-(w-v)) ≤ (v-β)*(w-u)*(Z-v)*(b-a) := by
  obtain ⟨a,b,ha,hb',hs⟩ := h.slope
  refine ⟨a,b,ha,hb',?_⟩
  rw [show w-u = w-v+(v-u) by ring]
  apply project (mul_pos h.fu h.gv) h.mono (sub_pos.mpr (hb.trans hv))
    (sub_pos.mpr hb) (sub_pos.mpr hv) (sub_pos.mpr hw)
    (sub_le_sub_right hz v) hs _ (mul_pos h.fv h.gu)
  rw [show w-v+(v-u) = w-u by ring,show Z-v+(v-u) = Z-u by ring]
  linear_combination g v*(w-v)*hu - g u*(w-u)*ht

end Link

end
end SPR.N9.Chord66
