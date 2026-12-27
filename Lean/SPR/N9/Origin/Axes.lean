import SPR.N9.Origin.Layout
import SPR.N9.Origin.Translate
import SPR.N9.Pivot.Products

/-!
# Actual values after translating the reverse octic spectrum
-/

namespace SPR.N9.Origin

noncomputable section


open Polynomial Bands Ratio Shift

namespace Block

variable (B : Block)

open SPR.N8 SPR.N8.Central

abbrev amp := B.P.coeff 4 * B.F.coeff 4
abbrev cost := (B.D.P false).coeff 3 * B.H.coeff 4

theorem top : (taylor B.ε B.S).coeff 8 = B.amp :=
  (moved_top (B.valid.sheet false false).degree _).trans (B.valid.lead_eq false false)

theorem even (t : ℝ) :
    B.P.eval (t+B.ε) * B.F.eval (t+B.ε) = B.amp * evenProduct B.shape t := by
  rw [P,F,amp,P,F,B.valid.hi_eval,B.valid.edge_eval]
  have he (z : ℝ) : t+B.ε-z = -(z-B.ε-t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  exact mul_mul_mul_comm _ _ _ _

theorem odd (t : ℝ) :
    (B.D.P false).eval (t+B.ε) * B.H.eval (t+B.ε) =
      B.cost * oddProduct B.shape t := by
  have ho : (B.D.P false).eval (t+B.ε) = -((B.D.P false).coeff 3) *
      ((B.shape.c-t)*(B.shape.d-t)*(B.shape.j-t)) := by
    conv_lhs => rw [B.valid.lo_factor]
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    have he (z : ℝ) : t+B.ε-z = -(z-B.ε-t) := by ring
    simp only [he,mul_neg,neg_mul,neg_neg]
    rfl
  have hv : B.H.eval (t+B.ε) = -B.H.coeff 4 *
      (t * ((B.shape.ξ-t)*(B.shape.β-t)*(B.shape.N-t))) := by
    rw [H,B.valid.edge_eval]
    change B.H.coeff 4 * ((t+B.ε-B.ε)*(t+B.ε-B.ξ)*(t+B.ε-B.β)*(t+B.ε-B.N)) = _
    rw [add_sub_cancel_right]
    have he (z : ℝ) : t+B.ε-z = -(z-B.ε-t) := by ring
    simp only [he,mul_neg,neg_mul,neg_neg,mul_assoc]
    rfl
  rw [ho,hv,cost,oddProduct]
  simp only [neg_mul,mul_neg,neg_neg]
  ac_rfl

theorem anchor : Pivot.Values B.shape (taylor B.ε B.S) B.amp (fun _ ↦ B.cost) := by
  constructor
  intro t
  rw [taylor_eval,S,Data.Q,eval_add,eval_mul,eval_mul,add_comm]
  exact congrArg₂ (· + ·) (B.even t) (B.odd t)

theorem four : Middle.Four (taylor B.ε B.P) B.shape.r B.shape.s B.shape.h B.shape.l := by
  refine ⟨(natDegree_taylor B.P _).trans_le B.valid.hi,B.shape.rs,
    B.shape.sx.trans (B.shape.xy.trans B.shape.yh),B.shape.hl,?_,?_,?_,?_⟩
  · exact (moved B.P B.ε B.r).trans (B.valid.weak true 2 (by decide) (by decide) (by decide))
  · exact (moved B.P B.ε B.s).trans (B.valid.weak true 4 (by decide) (by decide) (by decide))
  · exact (moved B.P B.ε B.h).trans (B.valid.weak true 6 (by decide) (by decide) (by decide))
  exact (moved B.P B.ε B.l).trans (B.valid.weak true 8 (by decide) (by decide) (by decide))

theorem good : Middle.Width (taylor B.ε B.E) :=
  moved_width B.ep ⟨(natDegree_sub_le _ _).trans
    (max_le (B.valid.deg true true) (B.valid.deg true false)),B.valid.widths true,
    B.valid.pos true⟩

end Block

end
end SPR.N9.Origin

