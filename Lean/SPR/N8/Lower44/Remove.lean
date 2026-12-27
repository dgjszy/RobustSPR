import SPR.N8.Lower44.Amplitude
import SPR.N8.Five.Residual

/-!
# Removing the three lower double contacts
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open Five General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

theorem remove :
    let A := place R h
    ∃ L : Twin.Pair, ∀ z, (View.spectrum K W.poly o false false).eval z =
      scale W o * A.S L z := by
  let A := place R h
  have hs : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have ht := W.atNode_zero o t
  have hx := W.atNode_zero o x
  have hy := W.atNode_zero o y
  dsimp only at ht hx hy
  have hh := h
  obtain ⟨_,_,uv,xy,mp,ct,ca,cu,cv,cx,cy,cm,cp,st,sa,su,sv,sx,sy,sm,sp⟩ := hh
  rw [ct] at ht
  rw [cx] at hx
  rw [cy] at hy
  obtain ⟨_,hp,hf,_⟩ := amplitudes R h
  obtain ⟨L,he⟩ := factorS A (W.ray o false false hs)
    (Nat.le_of_add_right_le (W.spectrum_degree _ _ _))
    ((hf false).trans_gt hp) ht hx hy
  rw [hf] at he
  exact ⟨L,he⟩

end
end SPR.N8.Lower44

