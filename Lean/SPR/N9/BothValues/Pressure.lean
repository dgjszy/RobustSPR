import SPR.N9.ThreeMoves.Barrier
import SPR.N9.SecantPins.Two

/-!
# The three simultaneous moves in reciprocal distances
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


/-- Express the two sides using ρ instead of the first contact. -/
theorem improve :
    firstRate C * C.multiplierRatio C.y ≤ lastRate C * C.multiplierRatio C.v := by
  have hv := (C.old_pos.trans C.premium.1).trans C.strict_rate
  have h := sub_pos.mpr (ρv C)
  have h' := sub_pos.mpr ((ρv C).trans C.vy)
  have ht : (C.v-C.cutPoint)/(C.v-C.ρ) ≤ (C.y-C.cutPoint)/(C.y-C.ρ) := by
    rw [div_le_div_iff₀ h h']
    have hk : C.ρ ≤ C.cutPoint := le_max_right _ _
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr C.vy).le]
  rw [shift_first,shift_last,mul_right_comm,mul_right_comm (C.rate C.y)]
  exact mul_le_mul C.three_moves ht
    (div_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) h).le (mul_pos hv C.ratio_at_v).le

def firstShift :=
  (right C.y C.v+left C.K C.v)*(right C.x C.v-right C.y C.v)*
    (right C.γ C.v-right C.y C.v)
def lastShift :=
  (right C.y C.v+left C.i C.v)*(right C.k C.v-right C.y C.v)*
    (right C.n C.v-right C.y C.v)

private theorem aux (v y s t : ℝ) (hs : s ≠ v) (ht : t ≠ v)
    (hy : v ≠ y) (he : t ≠ y) :
    ((y-s)/(y-t)) = ((v-s)/(v-t))*((1/(y-v)+1/(v-s))/(1/(y-v)+1/(v-t))) := by
  have hp : 1/(y-v)+1/(v-t) = (y-t)/((y-v)*(v-t)) := by
    have hx := sub_ne_zero.mpr hy.symm
    have hd := sub_ne_zero.mpr ht.symm
    field_simp
    ring
  rw [hp]
  have ha := sub_ne_zero.mpr hs.symm
  have hb := sub_ne_zero.mpr ht.symm
  have hc := sub_ne_zero.mpr hy.symm
  have hd := sub_ne_zero.mpr he.symm
  field_simp
  ring

private theorem ratio_id :
    C.multiplierRatio C.y = C.multiplierRatio C.v * (firstShift C / lastShift C) := by
  have hx := C.vd.trans C.dx
  have ht := C.vγ.trans C.γn
  have step (s t : ℝ) (hs : C.v < s) (hu : C.v < t) (hy : t < C.y) :
      (C.y-s)/(C.y-t) =
        (C.v-s)/(C.v-t)*((right s C.v-right C.y C.v)/(right t C.v-right C.y C.v)) := by
    rw [aux _ _ _ _ hs.ne' hu.ne' C.vy.ne hy.ne]
    have he (a : ℝ) : 1/(C.y-C.v)+1/(C.v-a) = -(right a C.v-right C.y C.v) := by
      rw [← neg_sub a C.v,div_neg]
      unfold TwoPrices.right
      ring
    rw [he s,he t,neg_div_neg_eq]
  rw [Layout.multiplierRatio,
    aux _ _ _ _ C.Kv.ne (C.iK.trans C.Kv).ne C.vy.ne (C.iK.trans (C.Kv.trans C.vy)).ne,
    step _ _ hx (hx.trans C.xk) (C.kn.trans C.ny),step _ _ C.vγ ht C.ny,
    Layout.multiplierRatio,firstShift,lastShift,mul_div_mul_comm,mul_div_mul_comm]
  unfold TwoPrices.left TwoPrices.right
  ring

theorem last_positive : 0 < lastShift C := by
  have hk := one_div_lt_one_div_of_lt (sub_pos.mpr (C.vd.trans (C.dx.trans C.xk)))
    (sub_lt_sub_right (C.kn.trans C.ny) C.v)
  have hn := one_div_lt_one_div_of_lt (sub_pos.mpr (C.vγ.trans C.γn))
    (sub_lt_sub_right C.ny C.v)
  exact mul_pos (mul_pos (add_pos (right_pos C.vy) (left_pos (C.iK.trans C.Kv)))
    (sub_pos.mpr hk)) (sub_pos.mpr hn)

/-- Sharpen the true-axis test, with x retained only through one reciprocal. -/
theorem shifted : firstRate C * firstShift C ≤ lastRate C * lastShift C := by
  have h := improve C
  rw [ratio_id] at h
  rw [← mul_assoc,mul_right_comm] at h
  have hm := le_of_mul_le_mul_right h C.ratio_at_v
  rw [← mul_div_assoc,div_le_iff₀ (last_positive C)] at hm
  exact hm

end
end SPR.N9.BothValues
