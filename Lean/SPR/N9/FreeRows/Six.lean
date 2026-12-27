import SPR.N9.FreeRows.Contact

/-!
# Recover the corner labels before dividing by any factors
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem touch_u : V.Touch false false V.u :=
  V.contact _ _ _ V.C.at_four

theorem touch_v : V.Touch false false V.v := by
  apply V.contact
  rw [sheet,taylor_eval,Frame.v,sub_add_cancel]
  exact V.C.fourH.zero _ _ (by decide) (by decide)

theorem touch_x : V.Touch true false 1 := by
  rw [← V.at_x]
  apply V.contact
  rw [sheet,taylor_eval,Frame.x,sub_add_cancel]
  exact V.C.five.zero _ _ (by decide) (by decide)

theorem touch_y : V.Touch true true V.y := by
  apply V.contact
  rw [sheet,taylor_eval,Frame.y,sub_add_cancel]
  exact V.C.six.zero _ _ (by decide) (by decide)

theorem touch_p : V.Touch false true V.p := by
  apply V.contact
  rw [sheet,taylor_eval,Frame.p,sub_add_cancel]
  exact V.C.seven.zero _ _ (by decide) (by decide)

theorem touch_q : V.Touch false true V.q := by
  apply V.contact
  rw [sheet,taylor_eval,Frame.q,sub_add_cancel]
  exact V.C.sevenH.zero _ _ (by decide) (by decide)


end SPR.N9.FreeRate.View
end
