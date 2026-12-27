import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Chord

/-!
# Weak odd-axis growth with and without the last root

No root is placed at a fictitious large frequency in the proper
numerator case. The cubic uses exactly its three finite levels.
-/

namespace SPR.N9.Mark

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r s : ℕ} {p q : Bool} (a : Mark R r p) (z : Mark R s q)

theorem odd_three (ht : d.chart.top) :
    growth a.x z.x (block b true) = step a.x z.x 0 +
      (step a.x z.x (R.w 2) + step a.x z.x (R.w 4) + step a.x z.x (R.w 6)) := by
  have hd := R.degree8
  have hx : (X : ℝ[X]).eval a.x ≠ 0 := by rw [eval_X]; exact a.pos.ne'
  have hy : (X : ℝ[X]).eval z.x ≠ 0 := by rw [eval_X]; exact z.pos.ne'
  have he : (oddAxis b).natDegree ≤ 3 := by
    have hm : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le R.ref.degree
    by_contra! hf
    have he : (oddAxis b).natDegree = 4 := by omega
    have hn : oddAxis b ≠ 0 := fun h ↦ a.odd_ne (by rw [h,eval_zero])
    apply leadingCoeff_ne_zero.mpr hn
    rw [leadingCoeff,he,coeff_oddAxis]
    simp [R.missing_top.mp ht]
  rw [show block b true = X * oddAxis b from rfl,
    growth_mul hx hy a.odd_ne z.odd_ne,growth_X]
  let f := ![R.w 2,R.w 4,R.w 6]
  have hs : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact R.w_lt (by decide : 0 < 2) (by decide : 2 < 4) (by omega)
    exact R.w_lt (by decide : 0 < 4) (by decide : 4 < 6) (by omega)
  have hz (i : Fin 3) : (oddAxis b).eval (f i) = 0 := by
    fin_cases i
    · exact R.w_odd 0 (by omega)
    · exact R.w_odd 1 (by omega)
    exact R.w_odd 2 (by omega)
  rw [factor_growth hs.injective he hz a.odd_ne z.odd_ne,Fin.sum_univ_three]
  rfl

theorem odd_cap (haz : a.x < z.x) (hz : s < 8) :
    growth a.x z.x (block b true) ≤ step a.x z.x 0 +
      (step a.x z.x (R.w 2) + step a.x z.x (R.w 4) + step a.x z.x (R.w 6)) := by
  cases ht : d.chart.top
  · rw [a.odd_growth z ht]
    have hn := step_neg haz (z.right 8 hz (by rw [R.degree9 ht]; decide))
    linarith
  exact (a.odd_three z ht).le

end SPR.N9.Mark

