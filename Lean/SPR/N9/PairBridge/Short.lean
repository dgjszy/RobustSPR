import SPR.N9.PairBridge.Budget

/-!
# Small separation with the actual secants, in the units g − i = 1
-/
namespace SPR.N9.PairBridge
noncomputable section

open SecPair PairJet TwinFee RightEven RightPair

namespace Desk

variable (P : Frame)

def b := P.q - P.g
def a := P.N - P.g
def e := P.m - P.i
def area := a P * (P.W - P.g)

theorem ap : 0 < a P := sub_pos.mpr (P.gp.trans P.pN)
theorem bp : 0 < b P := sub_pos.mpr (P.gp.trans P.lt)
theorem ab : a P ≤ b P := by
  unfold a b
  linarith only [P.Nq]

theorem bs : P.g + b P = P.q := by unfold b; ring
theorem step (hd : P.d = 1) : 1 + b P = P.V := by
  unfold Frame.d at hd
  unfold b Frame.V
  linarith only [hd]

theorem atLeast (hd : P.d = 1) : 1 ≤ P.g := by
  unfold Frame.d at hd
  linarith only [hd,P.low,P.αi]

theorem small_pay {G : Jet} {J K C r : ℝ} (hd : P.d = 1)
    (hs : b P ≤ 1 / 16) (hf : P.g^3 ≤ area P)
    (he : e P = (1 - P.h)^2 / (2 * (P.g - P.h) - (P.g - 1)))
    (hr : 0 ≤ r) (ht : r ≤ 1) (h : Quote P.toSpan G K J)
    (hk : K = cost (b P) P.g (e P) r) (hc : 0 < C)
    (hm : C ≤ P.g * (1 + b P) * (1 + 2 * P.h) * (1 + P.h) * (1 + r * b P)) :
    upper P (area P) ≤ u P * P.U * P.fee K J / (P.q * C) := by
  have hh : P.h < 1 := by
    unfold Frame.h
    unfold Frame.d at hd
    linarith only [hd,P.iY]
  have hu : b P ≤ P.U := by
    unfold b Frame.U
    linarith only [P.Yg]
  have hx : P.U = u P + P.gap := by unfold Frame.U u Span.gap; ring
  have ha : P.h + a P = u P + (P.N - P.p) := by unfold Frame.h a u; ring
  have hy : area P = a P * (P.B + b P) := by unfold area Frame.B b; ring
  have h₀ := bills (bp P) hs (atLeast P hd) hr ht P.hp hh he hu (up P)
    P.pos hx (sub_pos.mpr P.pN).le ha (ap P) (ab P) hf hy P.Bp.le
    (hk ▸ h.rise) hc.le hm
  rw [bs,step P hd,← hk,add_comm (b P)] at h₀
  rw [le_div_iff₀ (mul_pos P.qp hc),upper,hd,one_mul]
  exact h₀

end Desk

end
end SPR.N9.PairBridge
