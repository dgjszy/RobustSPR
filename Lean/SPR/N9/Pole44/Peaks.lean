import SPR.N9.Pole44.Early

/-!
# True lower normalization for the harmonic test
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

/-- Retain the two widths and the actual scale of the weak odd block. -/
def cost (u : Bool) := C.lo / C.scale u
def weight (u : Bool) := C.hi / C.scale u
def gain (u : Bool) := C.cost u * C.lead false true

theorem cp (u : Bool) : 0 < C.cost u := div_pos C.lop (C.sp _)
theorem wt (u : Bool) : 0 < C.weight u := div_pos C.hp (C.sp _)
theorem gp (u : Bool) : 0 < C.gain u := mul_pos (C.cp _) (C.lp _ _)
theorem cancelC (u : Bool) : C.scale u * C.cost u = C.lo := mul_div_cancel₀ _ (C.sp u).ne'
theorem cancelE (u : Bool) : C.scale u * C.weight u = C.hi := mul_div_cancel₀ _ (C.sp u).ne'

def Fact (L : SPR.N8.Twin.Pair) :=
  ∀ t, (C.S true false).eval t = C.scale false * C.fiveLayout.S L t

variable {L : SPR.N8.Twin.Pair} (H : C.Fact L)
include H

theorem side (t : ℝ) :
    (C.S true true).eval t = C.scale false *
      (C.fiveLayout.S L t + C.weight false * C.fiveLayout.X t * C.E.eval t) := by
  rw [← C.identity,H,C.high,mul_add,← mul_assoc (C.scale false),
    ← mul_assoc (C.scale false),C.cancelE]

omit H in
theorem opposite (t : ℝ) (v : Bool) :
    (C.S false v).eval t = (C.S true v).eval t +
      C.scale false * (C.cost false * TailPeak.core C.fiveLayout t * C.W.eval t) := by
  rw [C.read,C.read,C.evalW,← mul_assoc (C.scale false),← mul_assoc (C.scale false),
    C.cancelC]
  ring

theorem full (t : ℝ) :
    (C.S false true).eval t = C.scale false *
      (C.fiveLayout.S L t + C.cost false * TailPeak.core C.fiveLayout t * C.W.eval t +
        C.weight false * C.fiveLayout.X t * C.E.eval t) := by
  rw [C.opposite t true,C.side H]
  ring

omit H

def peak (he : C.row = 7) (L : SPR.N8.Twin.Pair) (H : C.Fact L) : TailPeak.Frame := by
  refine ⟨C.fiveLayout,L,C.W,C.E,C.cost false,C.weight false,C.cp _,C.wt _,
    C.width false,C.width true,C.jm he,?_,?_,?_,?_⟩
  · intro t ht
    exact nonneg_of_mul_nonneg_right
      ((C.side H t).symm.trans_ge ((C.sheet true true).nonneg _ ht.le)) (C.sp false)
  · intro t ht
    exact nonneg_of_mul_nonneg_right
      ((C.full H t).symm.trans_ge ((C.sheet false true).nonneg _ ht.le)) (C.sp false)
  · exact (mul_eq_zero.mp ((C.full H C.m).symm.trans (C.at_m he))).resolve_left (C.sp _).ne'
  exact (mul_eq_zero.mp ((C.full H C.p).symm.trans C.at_p)).resolve_left (C.sp _).ne'
end Chart
end
end SPR.N9.Pole44
