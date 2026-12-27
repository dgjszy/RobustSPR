import SPR.N8.Five.Amplitudes
import SPR.N8.Five.Residual

/-!
# The same leading scale for the two spectra on the lower even endpoint
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

theorem remove :
    let A := place R h
    ∃ (L : Twin.Pair) (Q : ℝ → ℝ), Form 4 1 Q ∧
      (∀ z, (View.spectrum K W.poly o false false).eval z = scale W o * A.S L z) ∧
      (∀ z, (View.spectrum K W.poly o false true).eval z = scale W o * (A.U z ^ 2 * Q z)) := by
  let A := place R h
  have hs : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have ht := W.atNode_zero o t
  have hx := W.atNode_zero o x
  have hy := W.atNode_zero o y
  have hu := W.atNode_zero o u
  have hv := W.atNode_zero o v
  dsimp only at ht hx hy hu hv
  have hh := h
  obtain ⟨_,_,uv,xy,mp,ct,ca,cu,cv,cx,cy,cm,cp,st,sa,su,sv,sx,sy,sm,sp⟩ := hh
  rw [ct] at ht
  rw [cx] at hx
  rw [cy] at hy
  rw [cu] at hu
  rw [cv] at hv
  obtain ⟨_,hp,hf,_⟩ := amplitudes R h
  obtain ⟨L,he⟩ := factorS A (W.ray o false false hs)
    (Nat.le_of_add_right_le (W.spectrum_degree _ _ _))
    ((hf false).trans_gt hp) ht hx hy
  obtain ⟨Q,hq,hg⟩ := factorQ A (W.ray o false true hs)
    (Nat.le_of_add_right_le (W.spectrum_degree _ _ _))
    ((hf true).trans_gt hp) hu hv
  rw [hf] at he hg
  exact ⟨L,Q,hq,he,hg⟩

end
end SPR.N8.Five
