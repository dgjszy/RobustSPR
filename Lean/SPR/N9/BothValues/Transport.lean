import SPR.N9.BothValues.Bridge
import SPR.N9.SecantPins.CrossValues

/-!
# Propagating the two true values to the fifth band
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


abbrev g (t : ℝ) := grow C t C.x
abbrev f (t : ℝ) := fall C t C.x

theorem ga {t : ℝ} (ht : t < C.v) : 0 < g C t := growing C ht (vx C)
theorem fa {t : ℝ} (ht : C.x < t) : 0 < f C t := falling C ht (vx C)
theorem g_lt {a b : ℝ} (ha : a < b) (hb : b < C.v) : g C a < g C b :=
  add_lt_add_right (mul_lt_mul_of_pos_left (lt_left ha hb) (travel_pos C)) _
theorem f_lt {a b : ℝ} (ha : C.v < a) (hb : a < b) : f C a < f C b :=
  sub_lt_sub_left (mul_lt_mul_of_pos_left (across C ha hb) (travel_pos C)) _

theorem trans_f :
    (C.F false).eval C.x = (C.F false).eval C.v *
      (g C C.α * g C C.i * f C C.Y * f C C.O) := by
  rw [C.Fminus,C.Fminus,← grow_eq C (αv C) C.x,← grow_eq C (iv C) C.x,
    ← fall_eq C (vY C) C.x,← fall_eq C (vO C) C.x]
  unfold g f
  ring

theorem trans_h :
    (C.H true).eval C.x = (C.H true).eval C.v *
      (g C C.ω * g C C.η * f C C.k * f C C.n) := by
  rw [C.Hminus,C.Hminus,← grow_eq C (ωv C) C.x,← grow_eq C C.ηv C.x,
    ← fall_eq C (vk C) C.x,← fall_eq C (vn C) C.x]
  unfold g f
  ring

def small_side := g C C.c * g C C.ω * g C C.η * f C C.j * f C C.k
def big_side := g C C.r * g C C.s * g C C.α * f C C.l * f C C.Y

theorem transport :
    ratio C * (g C C.i * f C C.h * f C C.O * big_side C) =
      ratioD C * f C C.n * small_side C := by
  have h := cross_eq C
  rw [trans_f,trans_h,frame] at h
  rw [ratio,div_mul_eq_mul_div,div_eq_iff (up C).ne']
  apply mul_left_cancel₀ (Fv_pos C).ne'
  unfold big_side small_side g f
  linear_combination h

end
end SPR.N9.BothValues
