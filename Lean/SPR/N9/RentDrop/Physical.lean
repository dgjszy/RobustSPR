import SPR.N9.RentDrop.Eliminate
import SPR.N9.RentDrop.Charts
import SPR.N9.TwoSides.Physical

/-!
# Necessary early data common to all four one-ended witnesses

The same frame is used for the early test, both secants and the
unprojected inequality that retains the actual fifth position.
-/
namespace SPR.N9
noncomputable section
open SPR.N8

structure Twelve.Frame.Prices (D : Twelve.Frame) (v : ℝ) : Prop where
  both : D.EndCosts 0
  contact : D.EndCosts D.τ
  fifth : D.Charged v
  cap : v < D.cutoff
  early : D.EarlyTest

theorem Twelve.Frame.Live.prices {D : Twelve.Frame} (h : D.Live) {v : ℝ}
    (hc : D.Charged v) (hg : 0 < D.pairGap) : D.Prices v :=
  ⟨h.end_costs le_rfl D.athe,h.end_costs (D.αp.trans D.ατ).le D.τa,
    hc,h.cap_at hc,h.early_test hc hg⟩

theorem Pole44.Chart.early_prices (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    (C.capture hs L).Prices C.v :=
  hv.prices (C.actual_drop hs hv) (C.single_matches hs L).split.1

theorem FreePin.Layout.early_prices (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) : (M.moved L).Prices (M.v - M.ω) :=
  hv.prices (M.actual_drop hv) (M.free_matches L).split.1

end
end SPR.N9
