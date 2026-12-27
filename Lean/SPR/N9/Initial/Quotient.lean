import SPR.N9.Initial.Cells

/-!
# Cancellation of the interlacing factors along the initial chord
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial Bands Ratio
open SPR.N9.Spur (Source)

variable (B : Source true) (b : Shift.Pin B.D 2 true)


theorem Xg : growth B.a b.t (B.D.P true) <
    step B.a b.t B.ε + step B.a b.t B.d := by
  have h := B.early.balance b B.valid true true (by decide) (by decide)
  rw [B.early.even_growth b B.valid,B.early.edge_growth b B.valid false true (by decide),
    B.early.edge_growth b B.valid true true (by decide)] at h
  have ha := ab B b
  have h₁ := step_middle (B.early.before true true 0 (by decide) (by decide))
    (B.valid.bands true true false true 0 1 (by decide))
    (b.after false true 1 (by decide) (by decide))
  have h₂ := step_right ha (bc B b) (B.valid.before true true 1 3 (by decide)
    (by decide) (by decide) (by decide))
  have h₃ := step_right ha ((by' B b).trans (B.yh.trans B.hj))
    (B.valid.before true true 3 7 (by decide) (by decide) (by decide) (by decide))
  have h₄ := step_right ha ((bx B b).trans
    (B.late.before false true 2 (by decide) (by decide)))
    (B.valid.bands false true true true 2 2 (by decide))
  have h₅ := step_neg ha ((by' B b).trans (B.yh.trans
    (B.valid.before false true 3 6 (by decide) (by decide) (by decide) (by decide))))
  linarith! only [h,h₁,h₂,h₃,h₄,h₅]

theorem Eg : growth B.a b.t (B.D.W true) <
    step B.a b.t B.τ + step B.a b.t (B.D.z true false 1) + step B.a b.t B.y := by
  have h₁ := B.valid.first true true (B.early.before true true 0 (by decide) (by decide))
  have h₂ := B.valid.second true true (b.after true true 0 (by decide) (by decide))
    (b.before true true 1 (by decide) (by decide))
  have h₃ := B.valid.second true false ((at' B).trans (a₀ B)) ((ab B b).trans (bi B b))
  have h₄ := B.valid.second true false (((at' B).trans (a₀ B)).trans (ab B b)) (bi B b)
  have hp := B.valid.pos true B.a B.early.pos
  have hq := Wp B b
  have hw : growth B.a b.t (B.D.W true) < growth B.a b.t (B.D.A true false) := by
    unfold growth
    conv_rhs => rw [← change_neg]
    apply change_lt hp hq (neg_pos.mpr h₃) (neg_pos.mpr h₄)
    simp only [Shift.Data.W,eval_sub]
    linarith! only [mul_pos_of_neg_of_neg h₂ h₃,mul_neg_of_neg_of_pos h₄ h₁]
  have hs : StrictMono (B.D.z true false) := fun _ _ ↦ B.valid.upper _ _
  rw [factor_growth hs.injective (B.valid.deg _ _) (B.valid.root true false)
    h₃.ne h₄.ne,Fin.sum_univ_four] at hw
  have ht := (bi B b).trans (hs (by decide : (1 : Fin 4) < 2))
  linarith only [hw,step_left (ab B b) (at' B) (a₀ B),step_right (ab B b) ht (ky B),
    step_neg (ab B b) (ht.trans (hs (by decide : (2 : Fin 4) < 3)))]

end
end SPR.N9.Initial

