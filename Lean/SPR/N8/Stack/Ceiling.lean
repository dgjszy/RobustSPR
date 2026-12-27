import SPR.N8.Stack.Bounds
import SPR.N8.Stack.Test

/-!
# Selecting the upper and lower bounds of the shared early rate
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem highE : Hi (eh b) F.E :=
  ((h.highM.weaken (div_pos F.zp (sub_pos.mpr F.yt)).le h.hf.ceiling.le).best
    h.limit).mul h.highG

theorem highA : Hi (Test.ah b) F.A :=
  (h.highE.weaken F.Ap.le h.hf.late.le).best ((h2.mul h.highB).weaken F.Ap.le h.hf.early)

theorem sum : (total b (Test.ah b)).valid 1 = false :=
  ((h2.mul (h.ah.add h.highB)).add h.highA).reject l1 h.hf.total

omit h in
theorem den {a b c s : Fr} (h : tangent a b c s = true) :
    0 < b.d ∧ 0 < c.d := by
  simp only [tangent,Bool.or_eq_true,Fr.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  let p := 2*(a+b)+c
  have he : 0 < p.d := by
    rcases h with h|h
    · exact Nat.pos_of_mul_pos_right h.1
    · exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
        (Nat.pos_of_mul_pos_right h.1))
  change 0 < 1*(a.d*b.d)*c.d at he
  exact ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right he)),
    Nat.pos_of_mul_pos_left he⟩

theorem test {x : Fr} (ht : Hi x F.A) : support b x = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [support,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hp,h₁⟩,h₂⟩ := hc
  have ha := h.pos 0 (by decide)
  have hs := h.pos 2 (by decide)
  obtain ⟨hb,hx⟩ := den h₂
  have ha' := above h.ah ha
  have hb' := above h.highB hb
  have hx' := above ht hx
  have hsp : 0 < val (b 2).lo := div_pos (by exact_mod_cast hp)
    (by exact_mod_cast (show 0 < (b 2).lo.d from hs))
  have he := h.hf.test _ _ _ _ ha' hb' hx' hsp (below h.sl hs)
  have hs' := exact_val (b 2).lo hs
  have hh := tangent_false (exact_val (b 0).hi ha) (exact_val (bh b) hb)
    (exact_val x hx) hs' (hs'.2.check l1 h₁) (by linarith only [ha',hb',hx',h.hf.total]) he
  exact Bool.false_ne_true (hh.symm.trans h₂)

set_option maxHeartbeats 800000 in
-- Reading the nested conditional needs additional reduction steps.
theorem lowA : Lo (lower b) F.A := by
  unfold lower
  split
  next hv =>
    obtain ⟨_,hd⟩ := den (Bool.and_eq_true_iff.mp hv).2
    obtain ⟨hl,hu⟩ := exact_val (Test.ah b/2) hd
    rcases le_total (val (Test.ah b/2)) F.A with ha|ha
    · exact hl.weaken ha
    exact False.elim (Bool.false_ne_true ((h.test (hu.weaken F.Ap.le ha)).symm.trans hv))
  · exact ⟨F.Ap.le,by simp [show (0 : Fr) = ⟨0,1⟩ from rfl,F.Ap.le]⟩

end Inside

end Test

end
end SPR.N8.Stack
