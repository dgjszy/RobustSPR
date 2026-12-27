import SPR.N9.Twin.Cap

/-!
# All three strict inequalities pass to a nested interval of the same product
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost

def amount (P : Panel) (x y : ℝ) := (1 - P.D) *
  ((1 - price P * P.H) * (1 + odds x) * (1 + odds y) + price P * odds x * odds y)
def balance (P : Panel) := 1 - price P * P.H

/-- The two log inequalities and the remaining algebraic charge on one interval. -/
structure Joint (P : Panel) (S : Segment) : Prop where
  left : P.H < S.x
  right : S.y < P.D
  pos : 0 < balance P
  cost : amount P S.x S.y < balance P
  first : 0 < firstForm P S.change
  last : 0 < lastForm P S.change

variable {P : Panel} {S T : Segment}

theorem cost_iff :
    amount P S.x S.y < balance P ↔
      (1 - P.D) * (1 - price P * P.H + price P * S.x * S.y) <
        (1 - S.x) * (1 - S.y) * (1 - price P * P.H) := by
  have hx := sub_pos.mpr S.x1
  have hy := sub_pos.mpr S.y1
  unfold amount odds balance
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem joint (h : Rise P) : Joint P (outer P) :=
  ⟨P.hg,P.fd,PanelPrice.small P h.second,cost_iff.mpr (PanelPrice.product P h.second),
    (two h).1,(two h).2⟩

theorem Joint.shrink (h : Joint P S) (N : Nest S T) : Joint P T := by
  obtain ⟨ha,hb⟩ := N.pay P h.right h.left
  rw [Segment.left,Segment.left] at ha
  rw [Segment.right,Segment.right] at hb
  refine ⟨h.left.trans_le N.left,N.right.trans_lt h.right,h.pos,?_,
    ?_,
    ?_⟩
  · refine lt_of_le_of_lt ?_ h.cost
    have hm := mul_le_mul_of_nonneg_left N.sums h.pos.le
    have ht := congrArg (fun r => balance P * r) N.prod
    have hr := congrArg (fun r => price P * r) N.prod
    unfold amount
    apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr P.d1).le
    unfold balance at hm ht
    linarith only [hm,ht,hr]
  · have he := (div_pos h.first S.pos).trans_le ha
    rwa [lt_div_iff₀ T.pos,zero_mul] at he
  have he := (div_pos h.last S.pos).trans_le hb
  rwa [lt_div_iff₀ T.pos,zero_mul] at he

end
end SPR.N9.Twin
