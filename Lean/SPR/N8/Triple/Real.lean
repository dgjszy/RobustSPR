import SPR.N8.Triple.Remove
import SPR.N8.TailPeak.FromData

/-!
# Construction of the upper triple on the actual box
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open General General.RadiusBound Five View Middle

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data}
  {t a b u v x y m p : Fin W.chart.rows} (R : W.Regular)
  (h : Pattern W.chart W.left W.right o true t a u v x y m p)

theorem upper (hp : B.toLayout = place R h) (hr : Realized W o B) (hl : TailPeak.Late B)
    (hc : cell W.chart W.left W.right o b = 2) (hs : source W.chart W.left W.right o b = 3) :
    Nonempty (Upper B) := by
  let V := View.spectrum K W.poly o true true
  let z := W.atNode o b
  have h₀ : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have ht : B.c < z := by
    rw [hp]
    exact (R.compare o b 1).1.mpr (by rw [hc]; decide)
  have hu : z < B.s := by
    rw [hp]
    exact (R.compare o b 2).2.mpr (by rw [hc]; decide)
  have hz : V.eval z = 0 := by
    have he := W.atNode_zero o b
    dsimp only at he
    rw [hc] at he
    exact he
  have hw := (amplitudes R h).2.1
  have h₁ := (R.four o).top (W.positive_at_start o h₀) (R.root_pos _ _)
  have h₂ := (W.even_four o true).top (E_zero W.stable _ _) (W.band_pos _ _ _)
  have hv : 0 < V.coeff 8 := by
    rw [W.spectrum_top,h₁.2,h₂.2]
    exact mul_pos h₁.1 h₂.1
  obtain ⟨hm,hp'⟩ := last_contacts R h
  obtain ⟨L,he⟩ := remove (B.cpos.trans ht) (hu.trans (B.sv.trans B.vm)) B.mp
    (W.ray o true true h₀) (Nat.le_of_add_right_le (W.spectrum_degree _ _ _)) hv hz
    (by rw [hp]; exact hm) (by rw [hp]; exact hp')
  refine ⟨⟨z,V.coeff 8/scale W o,L,ht,hu,hl.jm,?_,?_,?_,?_,?_⟩⟩
  · rw [hr.E]
    exact ev_degree _ ((evenWidth_degree K).trans (by decide))
  · rw [hr.H,hr.D,add_odd]
    have hh := W.actual_odd o b
    rw [hc,hs] at hh
    exact hh
  · exact (show 0 < B.H.eval B.m+B.D.eval B.m ∧ _ from hl.hit).1
  · have hh := hr.base B.r
    have hd : (ev o (evenAxis W.poly)).eval B.r = 0 := by
      rw [hp]
      exact (R.four o).first
    rw [View.spectrum,eval_add,eval_mul,hd,zero_mul,zero_add,eval_mul,eval_mul,eval_X,
      hr.axis,← hr.H] at hh
    apply mul_left_cancel₀ hw.ne'
    unfold corner Data.q
    rw [show B.X B.r = 0 by simp [Layout.X]]
    linarith only [hh]
  · intro w
    rw [div_mul_eq_mul_div,eq_div_iff hw.ne',mul_comm,← he]
    exact (hr.upper w).symm

end
end SPR.N8.Triple
