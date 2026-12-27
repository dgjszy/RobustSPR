import SPR.N9.Summit.OddEnd

/-!
# Replace the final two log factors by just the last upper odd root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem tail_step :
    L.earlyRate L.L₃ + L.earlyRate L.o < L.earlyRate L.W₄ + L.earlyRate L.δ := by
  have h := Residues.tail_cross L.ap L.ab L.bL₃ L.LN L.NW L.bo (fun _ => L.outer)
  have hc := L.bL₃.trans L.LN
  have hp {e : ℝ} (he : L.b < e) := Residues.edge_pos L.ab he
  have he {e : ℝ} (he : L.b < e) : Real.log (Residues.edge L.a L.b e) = L.earlyRate e := by
    rw [Residues.edge,Real.log_div (sub_pos.mpr he).ne'
      (sub_pos.mpr (L.ab.trans he)).ne',← neg_sub L.b e,← neg_sub L.a e,
      Real.log_neg_eq_log,Real.log_neg_eq_log]
    rfl
  have ht := Real.log_lt_log (mul_pos (hp L.bL₃) (hp L.bo)) h
  rw [Real.log_mul (hp L.bL₃).ne' (hp L.bo).ne',
    Real.log_mul (hp L.bW₄).ne' (hp hc).ne',he L.bL₃,he L.bo,he L.bW₄,he hc] at ht
  exact ht.trans (add_lt_add_right (step_right L.ab hc L.Nδ) _)

theorem first_W :
    L.earlyRate L.r + L.earlyRate L.s + 2 * L.earlyRate L.h + L.earlyRate L.ρ + L.earlyRate L.π <
    L.earlyRate 0 + L.earlyRate L.c + L.earlyRate L.d + L.earlyRate L.W₄ +
      L.earlyRate L.η + L.earlyRate L.B := by
  linarith only [L.early_account,L.tail_step,step_neg L.ab L.bz,
    step_right L.ab L.bh L.hγ,step_right L.ab (L.bh.trans L.hj) L.jl]

theorem early_W :
    L.stepU L.r + L.stepU L.s + L.stepU L.π + 2 * L.stepU L.h + L.stepU L.ρ +
      Real.log (L.H.eval L.a) <
    L.stepU 0 + L.stepU L.c + L.stepU L.d + L.stepU L.W₄ + L.stepU L.ξ + L.stepU L.A +
      Real.log (L.H₁.eval L.a) := by
  linarith only [L.balanceU,step_neg L.au (L.uh.trans (L.hj.trans (L.jl.trans L.lz))),
    step_right L.au L.uh L.hγ,step_right L.au (L.uh.trans L.hj) L.jl,step_right L.au L.uN L.Nδ]

theorem late_W :
    L.stepV L.r + L.stepV L.s + L.stepV L.h + L.stepV L.B +
      Real.log L.due + Real.log (L.H.eval L.a) <
    L.stepV 0 + L.stepV L.c + L.stepV L.d + L.stepV L.W₄ +
      L.stepV L.ξ + L.stepV L.A + Real.log (L.H₁.eval L.a) + Real.log L.bill.m := by
  linarith only [L.balanceV,L.log_bill,step_neg L.av (L.vh.trans (L.hj.trans (L.jl.trans L.lz))),
    step_right L.av L.vB L.Bk,step_right L.av (L.vh.trans L.hj) L.jl,step_right L.av L.vN L.Nn]

end
end SPR.N9.Bend.Fan
