import SPR.N9.SecondBill.UpperPrice

/-!
# Both demands at either endpoint
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem upper_price (he : Shift P) (l : Bool) (F : ℝ)
    (h : 0 ≤ high P l F) : ask P F ≤ P.q^2 * toll P l F := by
  have hm := mp P he l
  have hn := both_pos P l
  have hu := up P
  have hg := Desk.gp P
  have hm' : 0 < multiplier P l := by unfold multiplier; positivity
  simp only [high,add_mul,root_eq,cut_eq,read P he l F _ _ (sq_pos_of_pos hg)] at h
  apply le_of_mul_le_mul_left _ hm'
  unfold ask
  unfold multiplier at *
  linarith only [h]

theorem either (he : Shift P) (l : Bool) (F : ℝ)
    (h : tests P l F) :
    need P F ≤ P.q^2 * toll P l F ∧ ask P F ≤ P.q^2 * toll P l F := by
  obtain ⟨h₁,h₂⟩ := transport P l F h
  exact ⟨lower_price P he l F h₂,upper_price P he l F h₁⟩

end Ledger

end
end SPR.N9.SecondBill
