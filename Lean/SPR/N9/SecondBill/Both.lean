import SPR.N9.SecondBill.Remote

/-!
# The same choice of endpoint supplies both gain bounds
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem low_bound (h : need P (Desk.area P) ≤ P.q^2 * Desk.fee₁ P)
    (hs : spaced P) :
    Desk.value P (P.q/P.V) (boost P) ≤ Desk.fee₁ P + Extra.premium P := by
  have hv := P.Vp
  have hq := P.qp
  have hg : 1 ≤ P.q / P.V := (one_le_div hv).mpr (sub_le_self _ (P.low.trans P.αi).le)
  have hh := normalize P hg
  rw [show P.q/P.V - 1 = P.i/P.V by field_simp;unfold Frame.V;ring] at hh
  have hx : P.q / P.V * rebate P (Desk.area P) ≤ P.q / P.V * last P :=
    mul_le_mul_of_nonneg_left (low_square P hs) (div_pos hq hv).le
  rw [need] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  linarith only [hh,h,hx]

theorem high_bound (h : ask P (Desk.area P) ≤ P.q^2 * Desk.fee₁ P)
    (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    Desk.value P (Desk.upper P (Desk.area P)) (boost P) ≤ Desk.fee₁ P + Extra.premium P := by
  have hh := normalize P (excess P hf)
  have ht : Desk.upper P (Desk.area P)-1 =
      P.d * (Desk.area P-P.g^2)/(P.V * P.g^2) := by
    rw [tilt,add_sub_cancel_left,drift]
    ring
  rw [ht] at hh
  rw [ask] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos P.qp)
  linarith only [hh,h,ceiling P hs]

theorem both_bounds (he : Shift P) (hs : spaced P)
    (hf : Table.floor P ≤ Desk.area P) (h : ∀ l, tests P l (Desk.area P)) :
    Extra.Second P (Desk.upper P (Desk.area P)) (boost P) := by
  obtain ⟨l,hl⟩ := choice P hs hf
  obtain ⟨hv,hu⟩ := either P he l _ (h l)
  have hk := mul_le_mul_of_nonneg_left hl (sq_nonneg P.q)
  exact ⟨low_bound P (hv.trans hk) hs,high_bound P (hu.trans hk) hs hf⟩

end Ledger

end
end SPR.N9.SecondBill
