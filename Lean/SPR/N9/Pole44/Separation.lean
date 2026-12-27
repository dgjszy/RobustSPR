import SPR.N9.Pole44.Early
import SPR.N8.Chord44.Excess

/-!
# The generalized quartic chord applied in the translated chart
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem separation : C.a + C.b < C.r + C.s := by
  by_contra! ho
  have hx : (C.b-C.r)*(C.s-C.b) ≤ (C.a-C.r)*(C.s-C.a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr C.ab.le) (sub_nonneg.mpr ho)]
  have he (t : ℝ) : (C.F false).eval t + C.E.eval t = (C.F true).eval t := by
    rw [C.evalE]
    ring
  have hz : (C.F true).eval C.γ = 0 := by simp [C.evalF1]
  let P : Chord44.Physical :=
    ⟨⟨C.bands,hx⟩,C.P,C.F false,C.E,C.S true false,C.S true true,
      C.P_four,C.F_four,C.F_zero,C.width true,C.ray false,C.ray true,
      (C.sheet true false).degree,(C.sheet true true).degree,C.identity,C.at_a,C.at_b,
      C.at_τ,C.at_x,C.at_y,C.P_a,C.P_b,(he C.a).trans_gt C.above,(he C.b).trans_lt C.below_b,
      (he C.γ).trans hz,by simp [bands]⟩
  obtain ⟨Q,hQ⟩ := P.expand
  apply Q.no_same
  rw [show Q.switched = P.switched from congrArg
    (fun p : Chord44.Physical => p.switched) hQ]
  rfl
end Chart
end
end SPR.N9.Pole44
