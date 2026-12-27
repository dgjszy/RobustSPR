import SPR.N9.SecondBill.SquareHigh

/-!
# Recover the area term from the remote pole
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def last := P.q^2 * Desk.t P / (2 * P.B)

theorem ceiling (hs : spaced P) :
    root P + b P / P.V * cut P (Desk.area P) ≤
      Desk.upper P (Desk.area P) * last P := by
  have hv := P.Vp
  have hb := P.Bp
  have hg := Desk.gp P
  have hd := P.dp
  have ht := Desk.tn P
  have hq := P.qp
  have he : ratio P * P.B ≤ Desk.area P := by
    have hx : ratio P ≤ Desk.a P := lower P hs
    apply mul_le_mul hx _ hb.le (Desk.ap P).le
    unfold Frame.B
    linarith only [P.gp,P.lt]
  have hr := mul_le_mul_of_nonneg_left (high_square P hs)
    (div_pos (show 0 < b P from Desk.bp P) hv).le
  refine le_trans (add_le_add_right hr _) ?_
  have h₀ : Desk.upper P (Desk.area P) =
      P.d * Desk.area P / P.g^2 / P.V + b P / P.V := by rw [Desk.upper,add_div]; rfl
  rw [h₀,add_mul,last]
  apply add_le_add_left
  rw [root]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he ht]

theorem normalize {G : ℝ} (hg : 1 ≤ G) :
    P.q^2 * (Desk.value P G (boost P) - Extra.premium P) ≤
      demand P (G-1) - G * last P := by
  have he : 0 ≤ Desk.e P := sub_nonneg.mpr P.im
  have hv := P.Vp
  have hm := sub_pos.mpr (P.mp.trans P.lt)
  have hl : P.q - P.m ≤ P.V := sub_le_sub_left P.im _
  have hn : Desk.e P / P.V^2 ≤ G * (Desk.e P / (P.V * (P.q-P.m))) := by
    rw [sq]
    exact (div_le_div_of_nonneg_left he (mul_pos hv hm) (mul_le_mul_of_nonneg_left hl hv.le)).trans
      (le_mul_of_one_le_left (by positivity) hg)
  rw [Desk.value,boost,demand,last]
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (Desk.tn P)) (sq_nonneg P.q)
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

end Ledger

end
end SPR.N9.SecondBill
