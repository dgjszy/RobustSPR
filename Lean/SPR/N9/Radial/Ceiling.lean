import SPR.N9.Radial.MovingBound
import SPR.N9.Radial.Convert

/-!
# Complete moving comparison for the first charge
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

theorem moved_result (l : Bool) :
    ∃ A B : ℝ, 0 < B ∧ A / B = Table.floor P ∧ moved P l A B := by
  obtain ⟨A,B,hb,he,hr⟩ := Moving.bound l (radius P)
  have hd : P.h + D P = P.d := by unfold Frame.h D Frame.d; ring
  have hg : P.d + P.i = P.g := by unfold Frame.d; ring
  have hl : P.h + t P + R P = P.L := by unfold Frame.h t R Frame.L; ring
  have ht : t P + R P + j P = b P := by unfold t R j b Desk.b; ring
  have hv : P.d + t P = v P := by unfold Frame.d t v; ring
  have hV : P.d + b P = P.V := by unfold Frame.d b Desk.b Frame.V; ring
  have hu : P.h + t P = u P := by unfold Frame.h t u; ring
  have hU : P.h + b P = P.U := by unfold Frame.h b Desk.b Frame.U; ring
  have hp : P.g + t P = P.p := by unfold t; ring
  have hq : P.g + b P = P.q := Desk.bs P
  have hx : R P + j P = P.gap := by unfold R j Span.gap; ring
  rw [hd,hg,ht] at he
  refine ⟨A,B,hb,he,?_⟩
  simp only [Moving.form,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,hd,hg,ht,hv,hV,hU,
    hp,hq,hx,hu,show u P + R P = P.L by rw [← hu,hl]] at hr
  cases l <;> simp only [Bool.false_eq_true,if_true,if_false] at hr <;> exact hr

theorem both_tips (he : Shift P) (hs : spaced P) :
    expense₁ P (Table.floor P) ≤ bill P false (Table.floor P) (Desk.a P) := by
  have hx (l : Bool) : expense₁ P (Table.floor P) ≤ reading P l (Table.floor P) := by
    obtain ⟨A,B,hb,hf,h⟩ := moved_result P l
    rw [← hf]
    exact price P he l hb h
  have h0 : unit P false = b P := by simp [unit,point,W]
  have hu := div_pos (mid P true) (wp P true)
  have hl := sub_pos.mp ((span P).symm ▸ P.pos : 0 < b P - t P)
  have hh : b P ^ 2 ≤ Table.floor P := le_max_right _ _
  have ha := mul_pos (up P) P.Up
  unfold bill
  rcases tips (K := K P false) (J := J P false) hl hu (lower P hs) (Desk.ab P) hh with h|h
  · exact (hx true).trans ((rewrite_tip P true _).le.trans
      (mul_le_mul_of_nonneg_left h ha.le))
  have hv := (hx false).trans (rewrite_tip P false _).le
  rw [h0] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left h ha.le)

/-- Complete first moving-gain comparison. -/
theorem moving (he : Shift P) (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    Desk.value P (Desk.upper P (Desk.area P)) (boost P) ≤ Desk.fee₀ P := by
  have hs' := rising P hs hf
  have ht := deduction P hf
  have hu := both_tips P he hs
  rw [actual] at hs'
  rw [Desk.fee₀,le_div_iff₀ (mul_pos P.qp P.qp)]
  change _ ≤ u P * P.U * P.fee (rate P false) (Table.start P false)
  linarith only [hu,ht,hs']

end Lane

end
end SPR.N9.Radial
