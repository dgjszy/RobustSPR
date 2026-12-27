import SPR.N8.Reverse567.Read
import SPR.N8.Reverse567.Curve
import SPR.N8.Stack.Curve
import SPR.N8.QuarticCost.Catalogue

/-!
# Recovering both true widths in the negative chart
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {B : Frame} {m : ℝ}

/-- Transfer convexity before dividing by the two tail factors. -/
theorem Origin.curve (M : Origin W B m) : B.Curved := by
  intro a b c ha hab hbc
  have hs := W.even_width true
  have hp : 0 < base W := leading W false
  have he := Stack.TrueCuts.convex hs ha hab hbc
  rw [← M.evenWidth,← M.evenWidth,← M.evenWidth] at he
  refine ⟨hab,hbc,?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ hp.le
    rw [M.evenWidth]
    exact hs.pos a ha
  · apply div_nonneg _ (sub_pos.mpr hab).le
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ hp
    rw [M.evenWidth,M.evenWidth]
    exact hs.mono ha.le hab.le
  · rw [slopeAt,slopeAt,div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [he]

/-- The physical coordinates and both scale identities use one actual witness. -/
def Mapped (W : Witness K) (B : Frame) : Prop :=
  (∃ (R : W.Regular) (z a b u v x y p q : Fin W.chart.rows)
    (h : Pattern W.chart W.left W.right z a b u v x y p q), B.toLayout = place R h) ∧
  ∃ m, Origin W B m

/-- The last negative cut supplies simultaneous equations and both scale identities. -/
theorem physical (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ QuarticCost.negative) :
    ∃ B : Frame, B.Data ∧ B.Curved ∧ Mapped W B := by
  have ht : test W.chart W.cuts = true := by
    rw [QuarticCost.lists.1,List.mem_singleton] at hc
    rw [hn,hc]
    exact negative
  unfold test at ht
  dsimp only at ht
  have h := of_decide_eq_true ht
  have R : W.Regular := ⟨h.1,h.2.1⟩
  obtain ⟨B,hB,⟨m,M⟩,H⟩ := read R h
  exact ⟨B,H,M.curve,⟨R,_,_,_,_,_,_,_,_,_,h,hB⟩,m,M⟩

end
end SPR.N8.Reverse567
