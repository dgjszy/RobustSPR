import SPR.N9.RatioCost.Move

/-!
# Move both low roots at the physical fourth position
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- X bounds both S and P. Their mutual order is immaterial. -/
structure Spread where
  S : ℝ
  P : ℝ
  X : ℝ
  D : ℝ
  V : ℝ
  sx : S < X
  px : P < X
  vs : V < S
  vp : V < P
  dv : D < V
  v1 : V < 1

namespace Spread
variable (T : Spread)

def σ := T.V + (T.S - T.V) * (T.P - T.V) / (T.X - T.V)
theorem vx : T.V < T.X := T.vs.trans T.sx
theorem keep : (T.σ - T.V) * (T.X - T.V) = (T.S - T.V) * (T.P - T.V) := by
  rw [σ,add_sub_cancel_left,div_mul_cancel₀ _ (sub_pos.mpr T.vx).ne']
theorem lower : T.V < T.σ :=
  lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr T.vs) (sub_pos.mpr T.vp))
    (sub_pos.mpr T.vx))
theorem σs : T.σ < T.S := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr T.vx).le
  linarith only [T.keep,mul_pos (sub_pos.mpr T.vs) (sub_pos.mpr T.px)]
theorem σp : T.σ < T.P := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr T.vx).le
  linarith only [T.keep,mul_pos (sub_pos.mpr T.vp) (sub_pos.mpr T.sx)]
theorem sum : T.S + T.P < T.σ + T.X := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr T.vx).le
  linarith only [T.keep,mul_pos (sub_pos.mpr T.sx) (sub_pos.mpr T.px)]
theorem one (h : (1 - T.D) * (T.X - T.D) < (T.S - T.D) * (T.P - T.D)) :
    1 < T.σ := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (T.dv.trans T.vx)).le
  linarith only [T.keep,h,mul_pos (sub_pos.mpr T.dv) (sub_pos.mpr T.sum)]

theorem saving {x : ℝ} (hx : T.V < x) :
    (x - T.σ) * (x - T.X) < (x - T.S) * (x - T.P) := by
  linarith only [T.keep,mul_pos (sub_pos.mpr hx) (sub_pos.mpr T.sum)]

theorem price {u v : ℝ} (h : u / (T.X - T.V) ≤ v / (T.P - T.V)) :
    (T.σ - T.V) * u ≤ (T.S - T.V) * v := by
  rw [div_le_div_iff₀ (sub_pos.mpr T.vx) (sub_pos.mpr T.vp)] at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr T.vx)
  linarith only [mul_le_mul_of_nonneg_left h (sub_pos.mpr T.vs).le,
    congrArg (fun a => a * u) T.keep]

end Spread

end
end SPR.N9.RatioCost
