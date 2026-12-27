import SPR.N9.Radial.Scale
import SPR.N9.Radial.Edge

/-!
# Use the genuine fifth gap in the area comparison
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

theorem span : b P - t P = P.gap := by unfold b Desk.b t Span.gap; ring

theorem length (l : Bool) :
    unit P l - t P = P.gap * part P l / W P l := by
  have h := denom P
  cases l
  · simpa only [unit,point,part,W,Bool.false_eq_true,if_false,div_one,mul_one] using span P
  simp only [unit,point,part,W,w,if_true]
  field_simp
  ring

theorem lower (hs : spaced P) : unit P true ≤ Desk.a P := by
  rw [← sub_le_sub_iff_right (t P),length,div_le_iff₀ (wp P true)]
  have h₁ : s P = space P - w P := by unfold s space; ring
  have h₂ : Desk.a P - t P = P.N-P.p := by unfold Desk.a t; ring
  rw [spaced,h₁] at hs
  rw [h₂,W,part]
  simp only [if_true]
  unfold Span.gap
  linarith only [hs]

theorem rewrite_tip (l : Bool) (F : ℝ) :
    reading P l F = u P * P.U * charge (t P) (b P) (K P false) (J P false) F (unit P l) := by
  have hu := wp P l
  have hp := P.pos
  have he : b P - unit P l = P.gap - P.gap * part P l / W P l := by
    rw [← length]
    linarith only [span P]
  rw [reading,charge,he,length,span,amount,sum]
  generalize F / unit P l = z
  field_simp

def bill (two : Bool) (F x : ℝ) :=
  u P * P.U * charge (t P) (b P) (K P two) (J P two) F x

theorem good (he : Shift P) (hs : spaced P) :
    P.q^2 - t P * P.q + P.h * (Table.floor P - t P * b P) / (2 * P.U) -
      Desk.e P * Desk.t P ≤ bill P false (Table.floor P) (Desk.a P) := by
  have hx (l : Bool) := measure P he l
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

end Lane

end
end SPR.N9.Radial
