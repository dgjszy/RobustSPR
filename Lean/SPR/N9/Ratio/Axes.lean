import SPR.N9.Ratio.Location
import SPR.N9.Ratio.Readout

/-!
# Growth of the two weak axes at actual contact points

In the even axis the first root can be zero. In the odd axis the
factor t is included and the full formula requires an active top term.
-/

namespace SPR.N9.Mark

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r s : ℕ} {p q : Bool} (a : Mark R r p) (z : Mark R s q)

theorem even_growth :
    growth a.x z.x (block b false) =
      step a.x z.x (R.w 1) + step a.x z.x (R.w 3) +
      step a.x z.x (R.w 5) + step a.x z.x (R.w 7) := by
  have hd := R.degree8
  exact four_growth (R.w_lt (by decide) (by decide) (by omega))
    (R.w_lt (by decide) (by decide) (by omega))
    (R.w_lt (by decide) (by decide) (by omega))
    (evenAxis_degree_le R.ref.degree)
    (R.w_even 0 (by omega)) (R.w_even 1 (by omega))
    (R.w_even 2 (by omega)) (R.w_even 3 (by omega))
    (a.sign false).ne (z.sign false).ne

theorem odd_ne : (oddAxis b).eval a.x ≠ 0 := by
  have he : (X * oddAxis b).eval a.x ≠ 0 := (a.sign true).ne
  rw [eval_mul] at he
  exact right_ne_zero_of_mul he

theorem odd_growth (ht : d.chart.top = false) :
    growth a.x z.x (block b true) = step a.x z.x 0 +
      (step a.x z.x (R.w 2) + step a.x z.x (R.w 4) +
      step a.x z.x (R.w 6) + step a.x z.x (R.w 8)) := by
  have hd := R.degree9 ht
  have hx : (X : ℝ[X]).eval a.x ≠ 0 := by rw [eval_X]; exact a.pos.ne'
  have hy : (X : ℝ[X]).eval z.x ≠ 0 := by rw [eval_X]; exact z.pos.ne'
  rw [show block b true = X * oddAxis b from rfl,
    growth_mul hx hy a.odd_ne z.odd_ne,growth_X]
  congr 1
  exact four_growth (R.w_lt (by decide) (by decide) (by omega))
    (R.w_lt (by decide) (by decide) (by omega))
    (R.w_lt (by decide) (by decide) (by omega))
    (oddAxis_degree_le R.ref.degree)
    (R.w_odd 0 (by omega)) (R.w_odd 1 (by omega))
    (R.w_odd 2 (by omega)) (R.w_odd 3 (by omega))
    a.odd_ne z.odd_ne

end SPR.N9.Mark

