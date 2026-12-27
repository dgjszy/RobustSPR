import SPR.N8.Stack.Net
import SPR.N8.Stack.FramePeak
import SPR.N8.Stack.Secant
import SPR.N8.Stack.Close
import SPR.N8.Stack.Actual

/-!
# Excluding both tails of the three middle pairs
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

/-- Every reading fed to the finite cover is forced by one model. -/
theorem Model.observations {A : Central.Data} (B : Model A) : Observations B.frame := by
  have hb := B.fb
  refine ⟨?_,?_,B.gp,?_,B.left_over.trans_le B.ceiling,?_,?_,?_,B.edge,
    B.outside,B.remote,B.high,B.mass,B.width,?_⟩
  · rw [hb]; exact B.ba
  · rw [hb]; exact B.ab
  · rw [hb]; exact B.early
  · rw [hb]; exact B.total_gt
  · intro a b c s ha h' hc hs ht
    rw [hb] at h'
    exact B.test ha h' hc hs (B.th.le.trans (B.fh.symm.trans_le
      (sub_le_sub_right (one_div_le_one_div_of_le hs ht) _)))
  · intro l hl ha
    exact B.inside hl ha
  · intro t hi ht
    exact B.peak_bound hi ht

theorem Model.screen {A : Central.Data} (B : Model A)
    (bound : B.area < (B.J - B.H) * B.D₀) : Screen B.frame :=
  ⟨B.observations,(div_lt_one (sub_pos.mpr B.xj')).mpr (B.farJ bound),
    B.span bound,B.extra bound⟩

variable {z w : Fin W.chart.rows} (e : Ends W.chart W.left W.right o y z w)

include R h e

/-- No such pattern occurs in a regular witness in either orientation. -/
theorem impossible : False := by
  obtain ⟨A,T,h₀⟩ := actual R h e
  obtain ⟨P,hm⟩ := Slice.choose A
  let B : Model A := ⟨P,T,hm⟩
  exact Test.close _ (B.screen (B.reach h₀))

end
end SPR.N8.Stack
