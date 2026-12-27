import SPR.N9.Origin.Early
import SPR.N9.Origin.Late
import SPR.N9.Origin.Axes
import SPR.N9.Pivot.Actual
import SPR.N8.Central.Separation

/-!
# The unshifted distance inequality from the translated spectrum
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

namespace Block

variable (B : Block)


open SPR.N8

theorem actual : ∃ A : Central.Data,
    A.toLayout = B.shape ∧ A.S = taylor B.ε B.S := by
  have hs := B.valid.sheet false false
  apply Pivot.Sample.actual (K := B.amp) (f := fun _ ↦ B.cost) (P := taylor B.ε B.P)
    (W := taylor B.ε B.E)
  refine ⟨B.anchor,mul_pos B.valid.lead (B.valid.top true false),B.top.le,
    (natDegree_taylor B.S B.ε).trans_le hs.degree,?_,?_,?_,?_,B.four,B.good,?_,?_,?_,?_,?_,?_,
    Or.inl rfl,?_,?_⟩
  · intro t ht
    rw [taylor_eval]
    exact hs.nonneg _ (add_nonneg ht B.ep.le)
  · exact (moved B.S B.ε B.u).trans (B.mid.zero false false (by decide) (by decide))
  · exact (moved B.S B.ε B.v).trans (B.mid₂.zero false false (by decide) (by decide))
  · exact (moved B.S B.ε B.y).trans_gt (B.late_pos B.last)
  · intro t ht
    rw [taylor_eval,taylor_eval,taylor_eval]
    have he : B.S.eval (t+B.ε) + B.P.eval (t+B.ε) * B.E.eval (t+B.ε) =
        (B.D.Q false true).eval (t+B.ε) := by
      simp only [S,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
      ring
    rw [he]
    exact (B.valid.sheet false true).nonneg _ (add_pos ht B.ep).le
  · exact (moved B.P B.ε B.a).trans_lt (B.low.sign true)
  · exact (moved B.P B.ε B.b).trans_lt (B.high.sign true)
  · simpa only [shape,moved] using B.early_zero B.low
  · simpa only [shape,moved] using B.early_zero B.high
  · exact (moved B.S B.ε B.x).trans_gt (B.late_pos B.late)
  · simpa only [shape,moved_growth,moved_zero,moved_step] using B.first
  simpa only [shape,moved_growth,moved_step] using B.final_bound

theorem separation :
    (B.x - B.d) * (B.y - B.d) < (B.d - B.u) * (B.d - B.v) := by
  obtain ⟨A,hA,_⟩ := B.actual
  have h := A.separation
  rw [hA] at h
  simpa only [shape,sub_sub_sub_cancel_right] using h

end Block

end
end SPR.N9.Origin

