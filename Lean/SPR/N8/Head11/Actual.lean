import SPR.N8.Head11.Exclude
import SPR.N8.Head11.Raw

/-!
# Exclusion of the word 011334466 on a physical witness
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View

theorem impossible {K : Box 8} {W : Witness K} {o : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (h : Pattern W.chart W.left W.right o true t a u v x y m p)
    (hab : a < b) (cb : cell W.chart W.left W.right o b = 1)
    (sb : source W.chart W.left W.right o b = 2) : False := by
  have R : W.Regular := ⟨h.1,h.2.1⟩
  obtain ⟨B,hp,hr,ht⟩ := realize (W := W) R h
  have Z := layout R h hp hr hab cb sb
  apply Z.impossible _ (TailPeak.late R h hp ht)
  have hf := Z.fa
  unfold Bands.First
  rw [hp] at hf ⊢
  obtain ⟨_,_,_,_,_,_,ca,_,_,_,_,_,_,_,sa,_⟩ := h
  exact raw (W := W) ca cb sa sb hf

end
end SPR.N8.Head11
