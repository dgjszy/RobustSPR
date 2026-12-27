import SPR.N9.TwelveSingle.Extract

/-!
# Same odd summand and the actual scales at the two levels
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

variable (hs : C.row = 6) (L : Twin.Pair)

theorem xread (t : ℝ) : C.fiveLayout.X t = (C.capture hs L).weak t := by
  change (C.r-t)*(C.s-t)*(C.h-t)*(C.l-t) = (t-C.r)*(t-C.s)*(t-C.h)*(t-C.l)
  ring

theorem adjust (u : Bool) (t : ℝ) :
    (C.S true u).eval t = C.hi * (C.capture hs L).weak t * (C.F u).eval t +
      C.scale u * (C.gain u * (C.capture hs L).odd t) := by
  rw [C.read,C.xread hs L,C.evalJ1,gain,← mul_assoc (C.scale u),
    ← mul_assoc (C.scale u),C.cancelC,sub_eq_add_neg]
  congr 1
  change -(C.lo*((C.c-t)*(C.d-t)*(C.j-t))*(C.lead false true*(t*(t-C.η)*(t-C.β)*(t-C.ν)))) =
    C.lo*C.lead false true*(t*(t-C.c)*(t-C.d)*(t-C.j)*(t-C.η)*(t-C.β)*(t-C.ν))
  rw [← neg_sub t C.c,← neg_sub t C.d,← neg_sub t C.j]
  simp only [neg_mul,mul_neg,neg_neg,mul_comm,mul_left_comm,mul_assoc]

theorem lowerChart (t : ℝ) :
    (C.S true false).eval t = C.scale false * (C.capture hs L).S t := by
  rw [C.adjust hs L,C.evalF0,Twelve.Frame.S,mul_add]
  congr 1
  change C.hi * _ * (C.lead true false * (C.capture hs L).low t) =
    C.hi * C.lead true false * _
  ac_rfl

end
end SPR.N9.Pole44.Chart
