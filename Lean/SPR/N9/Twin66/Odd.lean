import SPR.N9.Twin66.Coordinates

/-!
# Moving both width readings without changing the original coefficients
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Gaps
variable (G : Gaps)

/-- In the t-v coordinate, the two projected products have the same
positive normalization i. -/
def width (x : ℝ) :=
  (x+G.b)*(1-G.i*x)*(x-G.X)*(x-G.Y) -
    G.a*(x-G.ω)*(1-G.q*x)*x*(x+G.d)

structure Coeffs (G : Gaps) where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  h₀ : 0 ≤ c₀
  h₁ : 0 ≤ c₁
  h₂ : 0 ≤ c₂
  h₃ : 0 ≤ c₃
  expansion : ∀ t, G.width t = c₀+c₁*(G.V+t)+c₂*(G.V+t)^2+c₃*(G.V+t)^3+G.B*(G.V+t)^4

end Gaps

namespace Marked
variable (T : Marked L) (I : Plot L)

theorem odd (t : ℝ) : (T.distances I).width t =
    (T.distances I).i * L.W.eval (L.v+t) := by
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  rw [I.difference]
  simp only [Gaps.width,Gaps.a,distances,Plot.A,Plot.a,Plot.B,Plot.b,Frame.V,Frame.U]
  field_simp
  ring

def coeffs : (T.distances I).Coeffs where
  c₀ := (T.distances I).i*L.W.coeff 0
  c₁ := (T.distances I).i*L.W.coeff 1
  c₂ := (T.distances I).i*L.W.coeff 2
  c₃ := (T.distances I).i*L.W.coeff 3
  h₀ := mul_nonneg (T.distances I).ip.le (L.ok.widths true 0)
  h₁ := mul_nonneg (T.distances I).ip.le (L.ok.widths true 1)
  h₂ := mul_nonneg (T.distances I).ip.le (L.ok.widths true 2)
  h₃ := mul_nonneg (T.distances I).ip.le (L.ok.widths true 3)
  expansion t := by
    rw [T.odd,eval_eq_sum_range' (Nat.lt_succ_of_le L.widths)]
    have hb : (T.distances I).B = (T.distances I).i*L.W.coeff 4 := by
      change _ * (1 + L.W.coeff 4 - 1) = _
      rw [add_sub_cancel_left]
    rw [hb]
    change _ = _ + _ * (L.v+t)^4
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      pow_zero,mul_one,pow_one,show (T.distances I).V = L.v from rfl]
    ring

end Marked

end
end SPR.N9.Twin66
