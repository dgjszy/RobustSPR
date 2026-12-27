import SPR.N8.Reverse567.Pay
import SPR.N8.Reverse567.Third

/-!
# Reading the third row against the same price at s
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def loss (B : Frame) :=
  (B.b - B.π) / (B.b - B.ξ) * (B.O * (B.δ - B.b) / (B.δ * (B.O - B.b)))

theorem lossSmall (B : Frame) : B.loss < 1 := by
  have dp := sub_pos.mpr B.ξb
  have dq := mul_pos B.δp (sub_pos.mpr B.bO)
  have h₁ := (div_lt_one dp).mpr (sub_lt_sub_left B.ξπ B.b)
  have h₂ : B.O*(B.δ-B.b) < B.δ*(B.O-B.b) := by
    linarith only [mul_pos B.bp (sub_pos.mpr B.δO)]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (div_nonneg (sub_pos.mpr B.πb).le dp.le) h₁ ((div_lt_one dq).mpr h₂).le

include H

set_option maxHeartbeats 1000000 in
-- The third contact and the amplitude balance produce a degree-twelve identity.
/-- All amplitudes cancel only after the leading coefficient identity. -/
theorem Data.factorB :
    B.G = B.Z B.b * (B.α / B.ρ) * ((B.b - B.r) / B.b) * ((B.b - B.ρ) / (B.b - B.c)) *
      ((B.s - B.b) / (B.A - B.b)) * (B.i / B.π) * (B.Y * (B.γ - B.b) / B.γ) * B.loss := by
  have dbd := sub_pos.mpr B.bd
  have dbj := sub_pos.mpr B.bj
  have dbN := sub_pos.mpr B.bN
  have dbh := sub_pos.mpr B.bh
  have dbl := sub_pos.mpr B.bl
  have dbO := sub_pos.mpr B.bO
  have dcb := sub_pos.mpr B.cb
  have dξb := sub_pos.mpr B.ξb
  have dbA := sub_pos.mpr B.bA
  have h_0 := B.bp
  have h_1 := B.ρp
  have h_2 := B.πp
  have h_3 := B.γp
  have h_4 := B.δp
  have hr := H.rowB
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.highE,Layout.highH,
    ↓reduceIte] at hr
  unfold Z loss
  field_simp
  have ht := congrArg (fun t => (B.h-B.b)*(B.l-B.b)*(B.b-B.r)*(B.b-B.ρ)*
    (B.s-B.b)*(B.γ-B.b)*(B.b-B.π)*(B.δ-B.b)*t) H.balance
  dsimp only at ht
  linarith only [ht,congrArg (fun t => B.ρ*B.π*B.γ*B.δ*t) hr]

set_option maxHeartbeats 600000 in
-- Compare the seven factors independently before combining them.
theorem Data.third (hh : B.price B.s < B.G) :
    (B.Y - B.s) * (1 - B.α / B.s) <
      B.α / B.a * ((B.b - B.r) / B.b) * ((B.b - B.a) / (B.b - B.c)) *
      ((B.s - B.b) / (B.i - B.b)) * (B.i / B.π) * (3 * (B.Y - B.π)) := by
  have hz := Zpos B.bs.le
  have hs := Zmono B.bs
  have hp := B.priced
  have drb := sub_pos.mpr B.rb
  have dbs := sub_pos.mpr B.bs
  have dbi := sub_pos.mpr B.bi
  have dbA := sub_pos.mpr B.bA
  have dcb := sub_pos.mpr B.cb
  have dρb := sub_pos.mpr B.ρb
  have dab := sub_pos.mpr B.ab
  have dbγ := sub_pos.mpr B.bγ
  have dsY := sub_pos.mpr B.sY
  have dπY := sub_pos.mpr B.πY
  have h_0 := B.bp
  have h_1 := B.ρp
  have h_2 := B.πp
  have h_3 := B.γp
  have h_4 := B.ip
  have h_5 := B.ap
  have h_6 := B.αp
  have h_7 := B.Yp
  rw [price,atS,mul_assoc] at hh
  apply lt_of_mul_lt_mul_left _ hz.le
  apply (mul_lt_mul_of_pos_right hs (mul_pos dsY hp)).trans
  apply hh.trans
  rw [H.factorB]
  apply lt_trans (mul_lt_of_lt_one_right (by positivity) B.lossSmall)
  rw [← mul_assoc (B.Z B.b),
    ← mul_assoc (B.Z B.b),
    ← mul_assoc (B.Z B.b),
    ← mul_assoc (B.Z B.b),
    ← mul_assoc (B.Z B.b)]
  have h₀ : B.Y*(B.γ-B.b)/B.γ < 3*(B.Y-B.π) := by
    rw [div_lt_iff₀ B.γp]
    linarith only [H.thirdTail]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h₀ (by positivity)) ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr <;> first | exact B.aρ | exact B.iA | linarith only [B.aρ,B.iA]

end Frame

end
end SPR.N8.Reverse567
