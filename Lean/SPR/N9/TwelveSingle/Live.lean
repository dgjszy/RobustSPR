import SPR.N9.TwelveSingle.Charts

/-!
# The twelve-root comparison on the actual row-six pair
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem real_live (hs : C.row = 6) :
    ∃ L : Twin.Pair, (C.capture hs L).Live ∧
      ∀ t, (C.S true true).eval t = C.scale true * (C.capture hs L).P t := by
  obtain ⟨L,h⟩ := C.peel hs
  have hz (t : ℝ) (he : (C.S true false).eval t = 0) : (C.capture hs L).S t = 0 := by
    rw [C.lowerChart hs L] at he
    exact (mul_eq_zero.mp he).resolve_left (C.sp _).ne'
  refine ⟨L,⟨?_,hz _ C.at_τ,hz _ C.at_x,.inl ⟨C.yh,hz _ C.at_y⟩⟩,h⟩
  intro t
  apply mul_left_cancel₀ (C.sp true).ne'
  rw [← h,C.adjust hs L,C.evalF1,mul_add (C.scale true)]
  congr 1
  change C.hi * _ * (C.lead true true * (C.capture hs L).high t) =
    C.hi * C.lead true true * _
  ac_rfl

end
end SPR.N9.Pole44.Chart
