import SPR.N9.CubicCut.Return

/-!
# Preserve the actual weak root in both fifth-position eliminations
-/
namespace SPR.N9.FinalFive
noncomputable section

open SPR.N8 SPR.General Polynomial

/-- In both directions the first price is tested at h itself. No bound on h
is substituted before eliminating the intermediate position. -/
theorem keep {D : Twelve.Frame} {F : D.Fifth} (b : Room115.Shared F)
    (hs : D.s < F.u) (hx : F.ξ < D.s) : F.fifthSigns D.h := by
  have he := F.at_h b.first.actual b.actual
  exact (F.fifth_iff b.actual hs D.βh).mp (F.eliminate b.actual hs hx D.βh he)

theorem keep_free {M : FreePin.Layout} {L : Twin.Pair} (h : TwoMarks M L) :
    (M.realFifth L).fifthSigns (M.h-M.ω) := by
  have hx : M.ξ < M.s := sub_lt_sub_right
    (M.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)) _
  have hs : M.s < M.K := M.su.trans (M.ui.trans M.iK)
  exact keep h.account.initial.account (sub_lt_sub_right hs M.ω) (sub_lt_sub_right hx M.ω)

/-- Both fifth-position scalar tests now use the same function on the two
charts. The single chart retains the earlier cut as well. -/
theorem actual_cases (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair) (h : M.Early P L),
      (M.realFifth h.joint.index L).fifthSigns M.cut ∧
      (M.realFifth h.joint.index L).fifthSigns M.h) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair), TwoMarks M L ∧
      (M.realFifth L).fifthSigns (M.h-M.ω) ∧ (M.realFifth L).outerSigns ∧
      (M.realFifth L).sixthSigns (M.p-M.ω) (M.q-M.ω)) := by
  rcases finite_cases hf with h | ⟨M,P,L,h,he⟩ | ⟨M,L,h,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨M,P,L,h,he,keep h.short.account M.su M.ξs⟩)
  · exact Or.inr (Or.inr ⟨M,L,h,keep_free h,he⟩)

end
end SPR.N9.FinalFive
