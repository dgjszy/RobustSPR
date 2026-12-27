import SPR.N9.Opposed.Lengths

/-!
# Selecting the two endpoints of the same cubic
-/

namespace SPR.N9.Opposed

noncomputable section


open Scalar

namespace Ends.Data

variable {h : Window} {e : Ends h} {w : Weights} (J : e.Data w)

include J


theorem above : 3*h.N < Scalar.rate h.N h.b h.d := by
  unfold Scalar.rate
  linarith only [J.N6,J.ranges.1,(dpos (h := h))]

theorem surplus : 0 < Scalar.rate h.N h.b h.d-2*h.b := by linarith only [J.above,(bN (h := h)),J.N6]

theorem left (hx : h.x ≤ h.b) :
    0 < raw h.N h.b h.d h.x + (h.k^2+h.Z^2)*(Scalar.rate h.N h.b h.d-2*h.b) := by
  have hh : 0 ≤ bonus h.N h.b h.d :=
    div_nonneg (mul_nonneg (sq_nonneg _) J.surplus.le) (by norm_num)
  have hu := add_pos_of_pos_of_nonneg (atEqual J.N6 J.ranges.1 (bN (h := h)) (dpos (h := h))) hh
  have ht := peak J.room.le hx (by linarith only [J.N6,J.ranges.1])
    (atLow J.N6 J.ranges.1 (bN (h := h)) (dpos (h := h))) hu
  have hj : h.b-1 < h.k+h.Z := by linarith only [(lower (h := h)),hx]
  have hp : (h.b-1)^2 < 2*(h.k^2+h.Z^2) := by
    linarith only [pow_lt_pow_left₀ hj
      (show 0 ≤ h.b-1 by linarith only [J.ranges.1]) (by decide : 2 ≠ 0),
      sq_nonneg (h.k-h.Z)]
  unfold bonus at ht
  linarith only [ht,mul_lt_mul_of_pos_right hp J.surplus]

theorem right (hm : h.m ≤ 4) (hx : h.b < h.x) :
    0 < raw h.N h.b h.d h.x := by
  have step (u : ℝ) (hu : h.x ≤ u) (hh : 0 < raw h.N h.b h.d u) :
      0 < raw h.N h.b h.d h.x := by
    have hp : 0 < 2*h.N+h.b := by linarith only [J.N6,J.ranges.1]
    simpa only [add_zero] using peak (c := 0) hx.le hu hp
      (by simpa using atEqual J.N6 J.ranges.1 (bN (h := h)) (dpos (h := h))) (by simpa using hh)
  rcases le_or_gt h.x 4 with h₁|h₁
  · exact step 4 h₁ (atFour (J.span hx).1 (J.span hx).2 (hx.trans_le h₁) (dpos (h := h)))
  rcases le_or_gt h.N 14 with h₂|h₂
  · obtain ⟨ha,hb⟩ := J.middle hm h₁ h₂
    exact step _ hb.le (atMedium (past h₁) ha (bN (h := h)) (dpos (h := h)))
  exact step _ (J.outer hm h₁).le (atFar h₂ J.ranges.1 (bN (h := h)) (dpos (h := h)))

theorem panel (hm : h.m ≤ 4) :
    0 < raw h.N h.b h.d h.x + (h.k^2+h.Z^2)*(Scalar.rate h.N h.b h.d-2*h.b) := by
  rcases le_or_gt h.x h.b with hx|hx
  · exact J.left hx
  exact add_pos_of_pos_of_nonneg (J.right hm hx)
    (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) J.surplus.le)

end Ends.Data

end
end SPR.N9.Opposed

