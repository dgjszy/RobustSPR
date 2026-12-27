import SPR.N9.FreeDomain.End

/-!
# A single affine denominator for both possible signs at the last row
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

/-- With t in the common coordinates the new denominator is l−s t. -/
structure Secant (s : ℝ) : Prop where
  low : V.Low
  le : s ≤ 1
  endpt : V.l - s * V.q ≤ (V.l - V.q) * V.χ V.q

theorem secants (L : V.Low) :
    V.Secant 0 ∨ ∃ s, V.Secant s ∧ 0 < s ∧ V.l - s * V.q = (V.l - V.q) * V.χ V.q := by
  rcases le_or_gt V.l ((V.l - V.q) * V.χ V.q) with h | h
  · exact Or.inl ⟨L,zero_le_one,by simpa using h⟩
  let s := (V.l - (V.l - V.q) * V.χ V.q) / V.q
  have he : V.l - s * V.q = (V.l - V.q) * V.χ V.q := by
    unfold s
    rw [div_mul_cancel₀ _ V.qp.ne',sub_sub_cancel]
  have hu : s ≤ 1 := by
    unfold s
    rw [div_le_iff₀ V.qp]
    linarith only [mul_le_mul_of_nonneg_left L.last (sub_nonneg.mpr V.ql.le)]
  exact Or.inr ⟨s,⟨L,hu,he.le⟩,div_pos (sub_pos.mpr h) V.qp,he⟩

def adjust (s t : ℝ) := (V.l - t) / (V.l - s * t)
def reduced (s t : ℝ) := V.adjust s t * V.J t

namespace Secant
variable {V : View} {s t : ℝ} (h : V.Secant s)
include h

theorem pos (ht : 0 < t) (hl : t < V.l) : 0 < V.l - s * t :=
  sub_pos.mpr ((mul_le_of_le_one_left ht.le h.le).trans_lt hl)

theorem pay (hm : t ∈ [V.v,1,V.y,V.p]) (ht : 0 < t) (hq : t < V.q) :
    1 ≤ V.adjust s t * V.χ t := by
  have hd : (V.χ V.q - 1) * t ≤ (V.χ t - 1) * V.q := by
    apply le_of_mul_le_mul_left _ (add_pos ht V.τp)
    rw [← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_left hq.le _) (sub_nonneg.mpr h.low.last)) ht.le).trans (h.low.drop t hm)
  rw [adjust,div_mul_eq_mul_div,le_div_iff₀ (h.pos ht (hq.trans V.ql)),one_mul]
  apply le_of_mul_le_mul_right _ V.qp
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (hq.trans V.ql).le),
    mul_le_mul_of_nonneg_left h.endpt ht.le,
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr h.low.last)) (sub_nonneg.mpr hq.le)]

theorem pay_v : 1 ≤ V.adjust s V.v * V.χ V.v :=
  h.pay (by simp) V.vp (V.v1.trans (V.δ1.trans V.δq))
theorem pay_one : 1 ≤ V.adjust s 1 * V.χ 1 := h.pay (by simp) one_pos (V.δ1.trans V.δq)
theorem pay_y : 1 ≤ V.adjust s V.y * V.χ V.y :=
  h.pay (by simp) V.y_pos (V.yp.trans V.pq)
theorem pay_p : 1 ≤ V.adjust s V.p * V.χ V.p := h.pay (by simp) V.pp V.pq

end Secant

end SPR.N9.FreeRate.View
end
