import SPR.N8.TailPeak.Model

/-!
# Univariate lower bounds for the last rate
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

open Mode

theorem two {a : ℝ} (ha : 1 < a) :
    2 ≤ g wide a := by
  have hd : 0 < 2*a-1 := by linarith
  norm_num [g,f,show wide ≠ slow by decide]
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith [sq_nonneg (a-1)]

theorem slowest {a : ℝ} (ha : 1 < a) (hb : a ≤ 29 / 20) :
    a ≤ (g wide a + U wide a / 6) * (2 - a) := by
  have hd : 0 < 2*a-1 := by linarith
  norm_num [g,U,Point.minimum,f,show wide ≠ slow by decide]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  field_simp
  apply sub_nonneg.mp
  have ht := sub_pos.mpr ha
  have hh := sub_nonneg.mpr hb
  let x := a-1
  let y := 29/20-a
  have he : a = (29*x/20+y)/(x+y) := by
    unfold x y
    field_simp; ring
  rw [he]
  have := show 0 < x from ht
  have := show 0 ≤ y from hh
  field_simp
  ring_nf
  positivity

theorem middle {a : ℝ} (ha : 29 / 20 ≤ a) : 5 / 2 ≤ g wide a + U wide a / 6 := by
  have hd : 0 < 2*a-1 := by linarith
  norm_num [g,U,Point.minimum,f,show wide ≠ slow by decide]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  field_simp
  apply sub_nonneg.mp
  generalize hx : a-29/20 = x
  have he : a = 29/20+x := by linarith
  have hp : 0 ≤ x := by linarith
  rw [he]
  ring_nf
  positivity

theorem upper {a : ℝ} (ha : 31 / 20 ≤ a) : 3 ≤ g narrow a + U narrow a / 6 := by
  have hd : 0 < 2*a-1 := by linarith
  norm_num [g,U,Point.minimum,f,show narrow ≠ slow by decide]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  field_simp
  apply sub_nonneg.mp
  generalize hx : a-31/20 = x
  have he : a = 31/20+x := by linarith
  have hp : 0 ≤ x := by linarith
  rw [he]
  ring_nf
  positivity

end Test

end
end SPR.N8.TailPeak
