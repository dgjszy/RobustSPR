import SPR.N9.Trident.Price
import SPR.N9.Trident.Coordinates

/-!
# The true loss at either late reading
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Triple (Window)
open QuarticCost

namespace Physical

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

theorem threshold (A : Upper B) : B.v + W.H * B.v < A.Λ := by
  unfold Window.H
  linarith only [U.j,U.m,A.threshold]

theorem thresholdZ (A : Upper B) (hh : A.Λ < B.l) : W.H < W.Z := by
  apply lt_of_mul_lt_mul_right _ B.vpos.le
  linarith only [threshold U A,hh,R.ln,U.n]

theorem ratio (A : Upper B) (hh : A.Λ < B.l) {q t : ℝ}
    (ht : q * B.v = t - B.v) (hq : q < W.H) :
    t < B.l ∧ e B * (B.l - A.Λ) ≤ e B * (B.l - t) * ((W.Z - W.H) / (W.Z - q)) := by
  have hz := thresholdZ U A hh
  have hv := B.vpos
  have hn := R.ln
  have hl := threshold U A
  have ha : t < A.Λ := by linarith only [ht,mul_lt_mul_of_pos_right hq hv,hl]
  refine ⟨ha.trans hh,?_⟩
  rw [mul_assoc (e B)]
  apply mul_le_mul_of_nonneg_left _ (en B)
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr (hq.trans hz))]
  apply le_of_mul_le_mul_right _ hv
  have he : (W.Z - q) * B.v = R.n - t := by linarith only [U.n,ht]
  have hf : R.n - A.Λ < (W.Z - W.H) * B.v := by linarith only [hl,U.n]
  rw [mul_assoc,mul_assoc (B.l - t),he]
  linarith only [mul_lt_mul_of_pos_left hf (sub_pos.mpr (ha.trans hh)),
    mul_pos (sub_pos.mpr hn) (sub_pos.mpr ha)]

end Physical

end
end SPR.N9.Trident

