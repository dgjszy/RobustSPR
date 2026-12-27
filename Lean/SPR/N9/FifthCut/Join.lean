import SPR.N9.FifthCut.Free

/-!
# Ninth-position elimination at either actual first pivot
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open SPR.N8 Terminal
open Terminal.Frame
variable (M : Layout)

theorem initial_test (L : Twin.Pair)
    (h : Ratio115.Tail (M.realFifth L) (M.p-M.ω) (M.q-M.ω)) :
    (M.moved L).window*(M.realFifth L).innerTest < 1 := by
  have ht : M.ξ < M.s := sub_lt_sub_right
    (M.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)) _
  exact (M.realFifth L).free_limit h.initial.account.first.early
    (sub_lt_sub_right (M.γn.trans (M.ny.trans (M.yj.trans M.jq))) M.ω)
    (sub_lt_sub_right (M.su.trans (M.ui.trans M.iK)) M.ω)
    (sub_lt_sub_right ht M.ω) h.third

end
end SPR.N9.FreePin.Layout
