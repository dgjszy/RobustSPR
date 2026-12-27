import SPR.N9.Trident.Loss
import SPR.N9.Trident.Necessary
import SPR.N9.Trident.Projected
import SPR.N8.QuarticCost.Second

/-!
# The second reading covers the remaining distances
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Triple (Window)
open QuarticCost

namespace Physical

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

open Quote

open QuarticCost.Physical (placeK)

theorem fundK (A : Upper B) (hh : A.Λ < B.l) (Q : Quote W) (h : W.O < 2 * W.J) :
    e B * (B.l - A.Λ) ≤ B.γ * I.ω * I.ζ * delta W := by
  obtain ⟨hp',hf⟩ := placeK Q h
  obtain ⟨hl,hr⟩ := ratio U A hh U.p hp'
  have ht := costK R A hl
  have hl' : e B * (B.l - R.k) ≤ B.γ * I.ω * I.ζ * W.x / (1 + W.P) := by
    rw [le_div_iff₀ (pv W)]
    apply le_of_mul_le_mul_right _ B.vpos
    rw [mul_assoc _ (1 + W.P),hp U,mul_assoc _ W.x,hx U]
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
  have hn := U.necessary A (d := Q.r + delta W - W.R) (w := 0)
    (by
      rw [zero_mul,add_zero]
      exact (fundK U A hh Q h).trans (mul_le_mul_of_nonneg_left
        (by linarith only [Q.lo]) (mul_pos (mul_pos B.gp I.wp) I.zp).le))
    (by linarith only [hp]) (by linarith only [he])
  rw [show W.R + (Q.r + delta W - W.R) = Q.r + delta W by ring] at hn
  exact (Q.secondBranch.trans_le (weaken he)).asymm hn

end Physical

end
end SPR.N9.Trident

