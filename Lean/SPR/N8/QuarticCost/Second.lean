import SPR.N8.QuarticCost.Ratio
import SPR.N8.QuarticCost.Coordinates
import SPR.N8.QuarticCost.Late
import SPR.N8.QuarticCost.Projected
import SPR.N8.Triple.Necessary

/-!
# The second reading when the first projected late root lies below the threshold
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple Five

namespace Physical

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

open Quote

omit U in
theorem placeK (Q : Quote W) (h : W.O < 2 * W.J) :
    W.P < W.H ∧ (W.Z - W.H) / (W.Z - W.P) ≤ W.v / (W.v + W.L) := by
  have hi : W.x < W.L := by
    apply lt_of_mul_lt_mul_right _ (vp W).le
    exact (Q.square h).1.trans (by
      rw [sq]
      exact mul_lt_mul_of_pos_left Q.late' (lp W))
  have hp : W.P < W.H := by unfold Window.x Window.L at hi; linarith only [hi]
  refine ⟨hp,?_⟩
  rw [div_le_div_iff₀ (sub_pos.mpr (hp.trans Q.late)) (add_pos (vp W) (lp W))]
  have hs := (Q.square h).1
  unfold Window.x Window.L Window.v at *
  linarith only [hs]

theorem fundK (A : Upper B) (hh : A.Λ < B.l) (Q : Quote W) (h : W.O < 2 * W.J) :
    e B * (B.l - A.Λ) ≤ B.γ * I.ω * I.ζ * delta W := by
  obtain ⟨hp',hf⟩ := placeK Q h
  obtain ⟨hl,hr⟩ := ratio U A hh U.p hp'
  have ht := costK R A hl
  have hl' : e B*(B.l-R.k) ≤ B.γ*I.ω*I.ζ*W.x/(1+W.P) := by
    rw [le_div_iff₀ (pv W)]
    apply le_of_mul_le_mul_right _ B.vpos
    rw [mul_assoc _ (1+W.P),hp U,mul_assoc _ W.x,hx U]
    exact ht
  have h₁ := (mul_nonneg (en B) (sub_pos.mpr hl).le)
  refine hr.trans ((mul_le_mul_of_nonneg_left hf h₁).trans ?_)
  refine (mul_le_mul_of_nonneg_right hl' (div_pos (vp W) (add_pos (vp W) (lp W))).le).trans_eq ?_
  rw [div_mul_div_comm,delta,← mul_div_assoc]
  ring

theorem excludeK (A : Upper B) (hh : A.Λ < B.l) (Q : Quote W)
    (h : W.O < 2 * W.J) : False := by
  have he := Q.d1 h
  have hp := add_nonneg Q.rp.le (dn W)
  have hn := U.necessary A (d := Q.r+delta W-W.R) (w := 0)
    (by
      rw [zero_mul,add_zero]
      exact (fundK U A hh Q h).trans (mul_le_mul_of_nonneg_left
        (by linarith only [Q.lo]) (mul_pos (mul_pos B.gp I.wp) I.zp).le))
    (by linarith only [hp]) (by linarith only [he])
  rw [show W.R+(Q.r+delta W-W.R) = Q.r+delta W by ring] at hn
  exact (Q.secondBranch.trans_le (weaken he)).asymm hn

end Physical

end
end SPR.N8.QuarticCost
