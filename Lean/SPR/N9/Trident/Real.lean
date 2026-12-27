import SPR.N9.Trident.Upper
import SPR.N9.Spaced.Physical
import SPR.N8.Triple.Remove

/-!
# The three actual upper contacts, including the earlier pin
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Origin

variable (B : Spur.Source true) (b : Shift.Pin B.D 3 true)

def full := taylor B.ε (B.D.Q false true)

theorem ray : Early.Ray (full B) := by
  refine ⟨?_,fun t ht ↦ B.nonneg false true ((neg_neg_of_pos B.ep).le.trans ht)⟩
  rw [full,← B.add_even false]
  have hx : 0 < B.layout.X 0 := by
    simp only [Layout.X,sub_zero]
    exact mul_pos (mul_pos (mul_pos B.layout.rpos B.layout.spos) B.layout.hpos) B.layout.lpos
  have he : 0 ≤ B.E.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact (B.physical true).coeff _
  exact add_pos_of_pos_of_nonneg B.q_ray.zero (mul_nonneg (mul_pos B.valid.lead hx).le he)

include b in
theorem real :
    ∃ F : Data, Spaced.Late F ∧ Nonempty (Upper F) := by
  obtain ⟨F,hf,hh,_,hw,_,h₀,_,h,hl⟩ := Spaced.late B
  let t := b.t - B.ε
  have hc : F.c < t := by
    change F.toLayout.c < t
    rw [hf]
    exact sub_lt_sub_right (b.left 3 (by decide) (by decide)) _
  have hs : t < F.s := by
    change t < F.toLayout.s
    rw [hf]
    exact sub_lt_sub_right (b.right 4 (by decide) (by decide)) _
  have h₈ : 0 < (full B).coeff 8 := by
    rw [full,moved_top (B.valid.sheet _ _).degree,B.valid.lead_eq]
    exact mul_pos B.valid.lead (B.valid.top _ _)
  have ht : (full B).eval t = 0 := (moved _ _ b.t).trans
    (b.zero false true (by decide) (by decide))
  have hm : (full B).eval F.m = 0 := by
    rw [full,h,hl.hit,mul_zero]
  have hp : (full B).eval F.p = 0 := by
    rw [full,h]
    exact mul_eq_zero_of_right _ F.end_at
  obtain ⟨L,hL⟩ := Triple.remove (F.cpos.trans hc) (hs.trans (F.sv.trans F.vm)) F.mp
    (ray B) (B.degree _ _) h₈ ht hm hp
  refine ⟨F,hl,⟨⟨t,(full B).coeff 8 / B.S.coeff 8,L,hc,hs,hl.jm,F.ew.degree,
    ?_,?_,?_,?_⟩⟩⟩
  · rw [hh,hw,B.higher,show t + B.ε = b.t from sub_add_cancel _ _]
    exact neg_neg_of_pos (B.valid.third false false
      (b.after false false 1 (by decide) (by decide))
      (b.before false false 2 (by decide) (by decide)))
  · change 0 < F.toLayout.m * F.H.eval F.toLayout.m + F.D.eval F.toLayout.m
    rw [hf,hh,hw,B.higher,show B.layout.m + B.ε = B.m from sub_add_cancel _ _]
    exact neg_pos.mpr (B.fourth false
      (B.left.after false false 2 (by decide) (by decide))
      (B.left.before false false 3 (by decide) (by decide)))
  · rw [corner,Data.q,h₀,show F.X F.r = 0 by simp [Layout.X]]
    unfold Layout.T core
    ring
  · intro w
    rw [div_mul_eq_mul_div,eq_div_iff B.pos.ne',mul_comm,← hL]
    exact (h w).symm

end
end SPR.N9.Trident

