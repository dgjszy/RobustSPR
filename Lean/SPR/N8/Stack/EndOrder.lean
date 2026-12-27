import SPR.N8.Stack.Overlap
import SPR.N8.Stack.Tail

/-!
# Both endings of the central three-pair pattern
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

def Ends (k : PhaseChart) (i j : ℕ) (o : Bool) (y z w : Fin k.rows) :=
  y < z ∧ z < w ∧ cell k i j o w = 6 ∧ source k i j o w = 7 ∧
  ((cell k i j o z = 5 ∧ source k i j o z = 4) ∨
    (o = true ∧ cell k i j o z = 6 ∧ source k i j o z = 5))

instance (k : PhaseChart) (i j : ℕ) (o : Bool) (y z w : Fin k.rows) :
    Decidable (Ends k i j o y z w) := by unfold Ends; infer_instance

variable {z w : Fin W.chart.rows} (e : Ends W.chart W.left W.right o y z w)
include e

theorem late_order : (place W R h).h < W.band o 5 false := by
  obtain ⟨hyz,hzw,cw,sw,⟨cz,sz⟩|⟨rfl,cz,sz⟩⟩ := e
  · have hz := W.band_cmp o z 4
    dsimp only at hz
    rw [cz,sz] at hz
    exact lt_trans ((R.compare o z 4).1.mpr (by rw [cz]; decide))
      (lt_trans (show W.atNode o z < W.band o 4 true from hz.2.mpr (by decide))
        (W.band_lt o (by decide)))
  · obtain ⟨h₁,h₂,ha,hb,hu,hv,hx,ca,cb,cu,cv,cx,_,sa,sb,su,sv,sx,_⟩ := h
    exact overlap R (a := a) (b := b) (u := u) (v := v) (w := z) (y := w)
      ⟨h₁,h₂,ha,hb,hu,hv.trans (hx.trans hyz),hzw,ca,cb,cu,cv,cz,cw,sa,sb,su,sv,sz,sw⟩ cx sx

theorem last_node :
    let A := place W R h
    A.N < W.atNode o w ∧ A.j < W.atNode o w ∧ W.atNode o w < A.l := by
  have he := e.2.2.1
  have hh := W.band_cmp o w 6
  dsimp only at hh
  rw [he,e.2.2.2.1] at hh
  have hu : W.band o 6 true < W.atNode o w := hh.1.mpr (by decide)
  exact ⟨lt_trans (W.band_lt _ (by decide)) hu,(R.compare _ _ 5).1.mpr (by rw [he]; decide),
    (R.compare _ _ 6).2.mpr (by rw [he]; decide)⟩

end
end SPR.N8.Stack
