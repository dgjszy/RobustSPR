import SPR.N8.Vertical.Mapped
import SPR.N8.Horizontal.Earlier

/-!
# Bounds for a polarized quadratic in the common coordinates
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Image mixed chi)
open Twin

variable {B : Pair} {c d m e : ℝ} (h : Image B c d m e)

include h

theorem center (hp : 0 ≤ B.m) : m ≤ e := by
  apply le_of_sq_le_sq _ h.ep.le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.dp)
  rw [← mul_pow,h.mx,pow_two (B.val d),← mul_assoc,h.sq]
  unfold Pair.val quad mixed
  linarith only [mul_nonneg (sq_nonneg (d-c)) (sub_nonneg.mpr (B.bound hp))]

theorem disk {a b : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d)
    (hp : B.p < a * b) (hm : 0 < B.m) :
    m ≤ e ∧ e ≤ 1 ∧ (chi c d a + chi c d b) / 2 ≤ m := by
  let q := (a+b)/2
  have hq : q < c := by unfold q; linarith only [hb,hc]
  have h₁ : 0 < q := by unfold q; linarith only [ha,hb]
  have h₂ : B.m < q := by
    apply lt_of_pow_lt_pow_left₀ 2 h₁.le
    unfold q
    linarith only [B.bound hm.le,hp,sq_nonneg (b-a)]
  obtain ⟨h₃,_,h₄,_⟩ := h.earlier h₁ h₂ hq hd
  refine ⟨center h hm.le,h₄,le_trans ?_ h₃⟩
  rw [Horizontal.chi_first (hb.trans hc) hd,Horizontal.chi_first hc hd,
    Horizontal.chi_first hq hd]
  have := sub_pos.mpr (hb.trans (hc.trans hd))
  have := sub_pos.mpr (hc.trans hd)
  have := sub_pos.mpr (hq.trans hd)
  field_simp
  unfold q
  linarith only [mul_nonneg (sq_nonneg (b-a)) (sub_nonneg.mpr hd.le)]

end
end SPR.N8.Vertical
