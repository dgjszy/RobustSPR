import SPR.N9.CommonCubic.Physical

/-!
# Three true-root readings of one monic cubic in reciprocal position
-/
namespace SPR.N9.CommonCubic
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)

/-- Multiplication by z³ makes the value at v into the leading coefficient. -/
def pulse (z : ℝ) :=
  (z+left C.c C.v)*(z-right C.d C.v)*(z-right C.j C.v)

/-- Only true data and the four contact positions occur in this reading. -/
def raw (t z : ℝ) :=
  pressure C * (fac C t)^2 * z^3 / ((C.F false).eval C.v * (C.H false).eval t)

theorem root_value {t : ℝ} (ht : (C.F true).eval t = 0) :
    pressure C * (fac C t)^2 = (C.F false).eval C.v * (C.H false).eval t *
      (grow C C.c t * fall C C.d t * fall C C.j t) := by
  have he := Band.transfer C t
  have hv : C.Vw.eval t =
      C.Vw.eval C.v * (grow C C.c t * fall C C.d t * fall C C.j t) := by
    rw [C.low,C.low,← grow_eq C (cv C) t,← fall_eq C C.vd t,← fall_eq C (vj C) t]
    ring
  rw [actual,ht,mul_zero,add_zero,hv] at he
  apply mul_left_cancel₀ C.Xpos.ne'
  unfold pressure
  linear_combination
    (C.H false).eval C.v * he -
    (C.H false).eval t * (grow C C.c t * fall C C.d t * fall C C.j t) * C.up_four.2.2

theorem reading {t z : ℝ} (ht : (C.F true).eval t = 0)
    (hh : (C.H false).eval t ≠ 0) (hz : z * (t - C.v) = 1) :
    raw C t z = pulse C z := by
  have hl : grow C C.c t * z = z+left C.c C.v := by
    unfold grow
    linear_combination left C.c C.v * hz
  have hr (s : ℝ) : fall C s t * z = z-right s C.v := by
    unfold fall
    linear_combination -right s C.v * hz
  rw [raw,div_eq_iff (mul_ne_zero (Fv_pos C).ne' hh),root_value C ht,pulse,
    ← hl,← hr,← hr]
  ring

def first := left C.π C.v
def last := right C.δ C.v
def middle := right C.γ C.v

theorem read_first : raw C C.π (-first C) = pulse C (-first C) := by
  apply reading C (by simp [C.Fplus]) (Hπ C).ne'
  rw [first,TwoPrices.left,← neg_sub C.v C.π,neg_mul_neg,one_div,
    inv_mul_cancel₀ (sub_pos.mpr (πv C)).ne']

theorem read_middle : raw C C.γ (middle C) = pulse C (middle C) := by
  have hn : (C.H false).eval C.γ < 0 := neg_pos.mp
    (pos_of_mul_pos_right (third_pos C) (Fv_pos C).le)
  apply reading C (by simp [C.Fplus]) hn.ne
  rw [middle,TwoPrices.right,one_div,inv_mul_cancel₀ (sub_pos.mpr C.vγ).ne']

theorem read_last : raw C C.δ (last C) = pulse C (last C) := by
  apply reading C (Fzero C) (Hδ C).ne'
  rw [last,TwoPrices.right,one_div,inv_mul_cancel₀ (sub_pos.mpr (vδ C)).ne']

end
end SPR.N9.CommonCubic
