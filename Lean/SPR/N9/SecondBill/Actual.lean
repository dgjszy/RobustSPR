import SPR.N9.SecondBill.Obtain

/-!
# One endpoint pays both bounds at the actual area
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem choice (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    ∃ l, toll P l (Desk.area P) ≤ Desk.fee₁ P := by
  have hb : b P^2 ≤ Desk.area P := (le_max_right _ _).trans hf
  have hm := div_pos (mid P true) (wp P true)
  have ht := sub_pos.mp ((span P).symm ▸ P.pos : 0 < b P - t P)
  have hx : ∃ l, charge (t P) (b P) (K P true) (J P true) (Desk.area P) (unit P l) ≤
      charge (t P) (b P) (K P true) (J P true) (Desk.area P) (Desk.a P) := by
    rcases tips (K := K P true) (J := J P true) ht hm (lower P hs) (Desk.ab P) hb with h|h
    · exact ⟨true,h⟩
    refine ⟨false,?_⟩
    rwa [show unit P false = b P by simp [unit,point,W]]
  obtain ⟨l,hl⟩ := hx
  have he : Desk.fee₁ P =
      bill P true (Desk.area P) (Desk.a P) / (P.q * allowance P true) := by
    rw [Lane.actual]
    rfl
  rw [he]
  exact ⟨l,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (mul_pos (up P) P.Up).le)
    (mul_pos P.qp (allowance_pos P true)).le⟩

theorem remaining (hs : spaced P) :
    t P * P.B ≤ residual P (Desk.area P) := by
  have hx : ratio P ≤ Desk.a P := lower P hs
  have hw := denom P
  have hh := hp P
  have he := mul_le_mul_of_nonneg_right hx (sub_pos.mpr ((P.gp.trans P.lt).trans P.qW)).le
  rw [ratio] at he
  rw [residual,Desk.area]
  field_simp at he ⊢
  unfold Frame.B b Desk.b
  linarith only [he]

end Ledger

end
end SPR.N9.SecondBill
