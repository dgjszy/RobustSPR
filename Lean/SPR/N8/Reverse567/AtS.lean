import SPR.N8.Reverse567.Secants

/-!
# Strict terminal comparison at the second weak root

Split the numerator using t−ρ=(t−ξ)+(ξ−ρ). The remaining terms are
positive multiples of reciprocal distances and their products. No division
by the distance between c and ξ is used.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def mainPart (B : Frame) :=
  (B.A - B.π) * (B.A - B.r) / (B.A - B.c) + (B.ξ - B.ρ)

def spreadAt (B : Frame) :=
  (B.A - B.r) * (B.A - B.π) - (B.A - B.c) * (B.A - B.ξ)

def residue (B : Frame) (t : ℝ) :=
  (B.c - B.r) * (B.π - B.c) / ((B.A - B.c) * (t - B.c)) +
    (B.ξ - B.ρ) * ((B.c - B.r - (B.π - B.ξ)) + B.spreadAt / (t - B.A)) / ((t - B.c) * (t - B.ξ))

set_option maxHeartbeats 800000 in
-- The rational identity is expanded with both possibly coincident poles.
/-- Partial fractions with the coincident poles left in a product. -/
theorem fullS {t : ℝ} (ht : B.A < t) :
    B.full B.s t = 1 + B.mainPart * (1 / (t - B.A)) + B.residue t := by
  have hs := sub_pos.mpr (B.sA.trans ht)
  have ha := sub_pos.mpr B.cA
  have ht' := sub_pos.mpr ht
  have hc := sub_pos.mpr (B.cA.trans ht)
  have hξ := sub_pos.mpr (B.ξA.trans ht)
  unfold full mainPart residue spreadAt
  field_simp
  ring

theorem spreadPos (hu : 1 < B.U B.u) : 0 < B.spreadAt := by
  have he := beyond B.uA hu
  rw [U,one_lt_div (mul_pos (sub_pos.mpr B.cA) (sub_pos.mpr B.ξA))] at he
  unfold spreadAt
  linarith only [he,mul_pos (sub_pos.mpr (B.ri.trans B.iA)) (sub_pos.mpr B.πs)]

include H

theorem Data.part (hu : 1 < B.U B.u) : B.s - B.α < B.mainPart := by
  have he := beyond B.uA hu
  rw [U,one_lt_div (mul_pos (sub_pos.mpr B.cA) (sub_pos.mpr B.ξA))] at he
  rw [mainPart,← sub_lt_iff_lt_add,lt_div_iff₀ (sub_pos.mpr B.cA)]
  have h₁ : B.ρ-B.α < B.A-B.π := by linarith only [H.first,B.iA]
  linarith only [he,mul_lt_mul_of_pos_right h₁ (sub_pos.mpr B.cA),
    mul_pos (sub_pos.mpr B.πs) (sub_pos.mpr B.rc)]

theorem Data.residue (hu : 1 < B.U B.u) : B.residue B.q < B.residue B.p := by
  have hc := sub_pos.mpr B.cA
  have hp := sub_pos.mpr (B.cA.trans B.Ap')
  have hq := sub_pos.mpr (B.cA.trans (B.Ap'.trans B.pq))
  have h₁ := sub_pos.mpr B.Ap'
  have h₂ := sub_pos.mpr (B.Ap'.trans B.pq)
  have h₃ := sub_pos.mpr (B.ξA.trans B.Ap')
  have h₄ := sub_pos.mpr (B.ξA.trans (B.Ap'.trans B.pq))
  have h₅ := sub_pos.mpr B.ρξ
  have h₆ := sub_pos.mpr B.rc
  have h₇ := sub_pos.mpr H.strict_cπ
  have h₈ : 0 < B.c-B.r-(B.π-B.ξ) := by linarith only [upperF hu,B.πs]
  have h₉ := spreadPos hu
  unfold Frame.residue
  gcongr <;> first | exact B.pq | exact B.pq.le

theorem Data.steepS (hu : 1 < B.U B.u) : B.Steep B.s := by
  apply steepOf (.inr ⟨rfl,hu⟩) (m := 1) (by simpa using H.sPrice hu)
  rw [fullS B.Ap',fullS (B.Ap'.trans B.pq),mul_one]
  have ht := mul_lt_mul_of_pos (H.part hu) (dmono B.sA B.Ap')
    (sub_pos.mpr B.αs) (dpos B.Ap')
  unfold diff at ht ⊢
  linarith only [ht,H.residue hu]

end Frame

end
end SPR.N8.Reverse567
