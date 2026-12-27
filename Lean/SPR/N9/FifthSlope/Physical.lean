import SPR.N9.FifthSlope.Erase

/-!
# Common quadratic obstruction in both true orientations of both single-end families
-/
namespace SPR.N9
noncomputable section
open SPR.N8

def Twelve.Frame.Fifth.Reduced {D : Twelve.Frame} (F : D.Fifth) : Prop :=
  0 < F.remainingX ∧
    (D.x - F.v) * (F.costAt 0 * (D.h - F.v)) < F.remainingX ∧
    F.crossTerm < F.remainingX * (F.remainingX - F.baseBill)

theorem Pole44.Chart.slope_reduced (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (h : (C.capture hs L).Live) :
    (C.realFifth hs L).Reduced :=
  (C.realFifth hs L).erase h (C.slope_tests hs h)

theorem FreePin.Layout.slope_reduced (M : FreePin.Layout)
    {L : Twin.Pair} (h : (M.moved L).Live) :
    (M.realFifth L).Reduced :=
  (M.realFifth L).erase h (M.slope_tests h)

end
end SPR.N9
