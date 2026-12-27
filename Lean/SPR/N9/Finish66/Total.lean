import SPR.N9.Finish66.Cube

/-!
# The three weighted sums have strictly positive value
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

variable {x : Box ℝ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem total_pos (s : Sign) (h : InBox x) : 0 < x.total s := by
  have hh := restored s h
  have he : 0 ≤ (N 100000000:ℝ)*x.total s-N 1 := by
    cases s <;> exact hh
  norm_num [N] at he
  linarith only [he]

theorem multiplier_nonneg (s : Sign) (h : InBox x) (j : ℕ) : 0 ≤ x.multiplier s j := by
  let c := weight s j
  have hd : 0 ≤ 1-2*x.d := by linarith only [h.hd.2]
  have hl : 0 ≤ 21-25*x.l := by linarith only [h.hl.2]
  have hh : 0 ≤ 5-7*x.h := by linarith only [h.hh.2]
  have hp := sub_nonneg.mpr h.hp.2
  have hz := sub_nonneg.mpr h.hz.2
  have := h.hp.1
  have := h.hz.1
  have := h.hd.1
  have := h.hl.1
  have := h.hh.1
  have h₅ (i : ℕ) : 0 ≤ x.fifth c i := by norm_num [Box.fifth,N];positivity
  have h₄ (i : ℕ) : 0 ≤ x.fourth c i := by
    have := h₅ i
    have := h₅ (i+2)
    norm_num [Box.fourth,N]
    positivity
  have h₃ (i : ℕ) : 0 ≤ x.third c i := by
    have := h₄ i
    have := h₄ (i+4)
    norm_num [Box.third,N]
    positivity
  have h₂ (i : ℕ) : 0 ≤ x.second c i := by
    have := h₃ i
    have := h₃ (i+8)
    norm_num [Box.second,N]
    positivity
  have := h₂ 0
  have := h₂ 16
  have := h₂ 32
  cases s <;> norm_num [Box.multiplier,Box.short,N] <;> positivity

end
end SPR.N9.Finish66
