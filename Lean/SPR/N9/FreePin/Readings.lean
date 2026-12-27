import SPR.N9.FreePin.Cone

/-!
# The four constraints in terms of ordinary widths alone
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

abbrev W (axis : Bool) (t : ℝ) := (C.D.W axis).eval (t+C.zero)

def evenTest (t g : ℝ) : Prop :=
  -((C.F false).eval t * (C.F true).eval t * C.W false t) ≤
    g*C.price.eval t*C.W true t

def oddTest (t g : ℝ) : Prop :=
  -((C.H false).eval t * (C.H true).eval t * C.W true t) ≤
    g*C.price.eval t*C.W false t

theorem even_iff {t g : ℝ}
    (hz : (C.sheet false false).eval t = 0) (hp : 0 < C.Xw.eval t) :
    C.toll t ≤ g*C.demand t ↔ C.evenTest t g := by
  have h₀ : C.Q t = C.Xw.eval t * C.W true t ∧
      (C.sheet true false).eval t = C.Vw.eval t * C.W false t ∧
      C.Vw.eval t * (C.H false).eval t = -(C.Xw.eval t * (C.F false).eval t) := by
    simp only [Q,sheet,Xw,Vw,W,H,F,taylor_eval,Data.W,Data.Q,eval_add,eval_mul,
      eval_sub] at hz ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith only [hz]
  rw [toll,demand,evenTest,h₀.1,h₀.2.1]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;>
    linarith only [h,congrArg (fun r : ℝ => r*(C.F true).eval t*C.W false t) h₀.2.2]

theorem odd_iff {t g : ℝ}
    (hz : (C.sheet true true).eval t = 0) (hp : C.Vw.eval t < 0) :
    C.toll t ≤ g*C.demand t ↔ C.oddTest t g := by
  have h₀ : C.Q t = -C.Vw.eval t * C.W false t ∧
      (C.sheet true false).eval t = -C.Xw.eval t * C.W true t ∧
      C.Xw.eval t * (C.F true).eval t = -(C.Vw.eval t * (C.H true).eval t) := by
    simp only [Q,sheet,Xw,Vw,W,H,F,taylor_eval,Data.W,Data.Q,eval_add,eval_mul,
      eval_sub] at hz ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith only [hz]
  rw [toll,demand,oddTest,h₀.1,h₀.2.1]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (neg_pos.mpr hp)]
  constructor <;> intro h <;>
    linarith only [h,congrArg (fun r : ℝ => r*(C.H false).eval t*C.W true t) h₀.2.2]

end
end SPR.N9.FreePin.Layout
