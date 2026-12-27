import SPR.N9.Opposed.AtLow
import SPR.N9.Opposed.AtEqual
import SPR.N9.Opposed.AtFour
import SPR.N9.Opposed.AtMedium
import SPR.N9.Opposed.AtFar
import SPR.N9.Opposed.Long

/-!
# The affine cutoffs controlling the cubic
-/

namespace SPR.N9.Opposed

noncomputable section


open Scalar

namespace Ends.Data

variable {h : Window} {e : Ends h} {w : Weights} (J : e.Data w)

include J


omit J in
theorem nN : h.n < h.N := lt_add_of_pos_right _ h.wp
theorem N6 : 6 < h.N := J.long.trans (nN (h := h))
omit J in
theorem bN : h.b < h.N := h.bn.trans (nN (h := h))
omit J in
theorem dpos : 0 < h.d := sub_pos.mpr (h.lT.trans (h.TA.trans h.one))

omit J in
theorem bill : h.N+h.x < (1+h.N)*h.p := by
  have ht := mul_pos h.zp (add_pos one_pos h.Rp)
  have hw := mul_pos (sub_pos.mpr (nN (h := h))) (add_pos one_pos h.pp)
  unfold Window.x
  linarith only [ht,hw,h.fee]

omit J in
theorem lower : 2*h.b-h.k-h.Z-1 < h.x := by
  unfold Window.x Window.N
  linarith only [h.lT,h.AC,h.one,h.slope,h.m₀]

theorem room : 13*h.b/20-1 < h.x := by
  have h₁ := (lower (h := h))
  have h₂ : 2*h.n < 1+h.K := by
    unfold Window.x Window.N at h₁
    linarith only [h₁,h.kb,h.pk,h.Zp,h.wp]
  have h₃ : 12*(1+h.Z) < 7*(1+3*h.b/5) := by
    apply lt_of_mul_lt_mul_left _ h.np.le
    have hi := mul_lt_mul_of_pos_right h₂ (add_pos one_pos h.zp)
    have hu := mul_lt_mul_of_pos_left J.ranges.2 (add_pos one_pos h.np)
    have hx := mul_pos (sub_pos.mpr J.long) (show 0 < 1+3*h.b/5 by
      have := h.bp; positivity)
    linarith only [hi,hu,hx,h.fee]
  linarith only [h₃,h.kb,h₁]

theorem span (hx : h.b < h.x) : 7 < h.N ∧ 5/3 < h.b := by
  have hm : 1 < h.p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+h.N by linarith only [J.N6])
    linarith only [(bill (h := h)),hx,J.ranges.1]
  refine ⟨?_,by linarith only [hm,J.ranges.2]⟩
  by_contra! hu
  have hh := h.seven ((nN (h := h)).le.trans hu)
  unfold Window.x at hx
  linarith only [hh,(nN (h := h)),h.zp,J.ranges.1,hx]

omit J in
theorem past (hx : 4 < h.x) : 9 < h.N := by
  by_contra! hu
  have hh := h.nine ((nN (h := h)).le.trans hu)
  unfold Window.x at hx
  linarith only [hh,(nN (h := h)),h.zp,hx]

theorem top (hm : h.m ≤ 4) :
    h.x < 2*h.b + 22/7 + h.d - h.p := by
  unfold Window.x Window.N Window.d
  linarith only [h.slope,hm,h.TA,h.Ct,J.head,h.pk,h.zp]

theorem outer (hm : h.m ≤ 4) (hx : 4 < h.x) :
    h.x < 2*h.b + 15/7 + h.d := by
  have hp : 1 < h.p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+h.N by linarith only [J.N6])
    linarith only [(bill (h := h)),hx]
  linarith only [hp,J.top hm]

theorem middle (hm : h.m ≤ 4) (hx : 4 < h.x) (ht : h.N ≤ 14) :
    2 < h.b ∧ h.x < 15*h.b/8 + 29/14 + h.d := by
  have hp : 1 < h.p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+h.N by linarith only [J.N6])
    linarith only [(bill (h := h)),hx]
  have hh : h.x-1 < 15*(h.p-1) := by
    linarith only [(bill (h := h)),mul_le_mul_of_nonneg_right ht (sub_pos.mpr hp).le]
  constructor
  · linarith only [J.ranges.2,hx,hh]
  linarith only [hh,J.top hm,(dpos (h := h))]

end Ends.Data

end
end SPR.N9.Opposed

